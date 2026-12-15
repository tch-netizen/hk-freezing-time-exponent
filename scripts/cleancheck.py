"""Offline clean verification of the flat Lean project, called by cleancheck.ps1.

Use only the pinned compiler, the read-only Mathlib cache and the output of
this invocation. The archived source snapshot, individual compiler outputs
and final report all live together under build/clean-*.
"""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parent.parent
REFERENCE = ROOT.parent / "AI4math"
BIN = REFERENCE / ".tools/lean-4.19.0-windows/bin"
LEAN = BIN / "lean.exe"
LAKE = REFERENCE / "dynamics/.deps/.lake"
MATHLIB = LAKE / "build/lib/lean"
REV = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
FROZEN = {
    "Challenge": "6d0c336150a42da02b25e1eb65deb58007cc078975e7d5fef59f5b2f1ac62553",
    "Exponent": "67a910dbccea8584f61e2660f1ec0c6b7f60a7d2ac68a0173be64d74042bc47a",
    "Fallback": "578b3381a4e07287be6d39f55d5c12c46405dd9d137f438299abab820f6a7818",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
HEADLINE = "'HK.exact_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]"
FORBIDDEN = re.compile(
    r"\b(sorry|admit|sorryAx|axiom|native_decide|implemented_by|extern|unsafe|"
    r"skipKernelTC|addDeclWithoutChecking|opaque|run_cmd|run_tac|elab|macro|"
    r"macro_rules|initialize|builtin_initialize)\b", re.IGNORECASE
)
REPORT = re.compile(
    r"'(.+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)"
)
AUDIT = "CleanDependencyCheck"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def plain(path):
    info = path.lstat()
    require(not info.st_file_attributes & stat.FILE_ATTRIBUTE_REPARSE_POINT,
            f"Unexpected link or junction at {path.name}")


def sources():
    plain(ROOT / "lean")
    result = {}
    for path in sorted((ROOT / "lean").rglob("*.lean")):
        plain(path)
        require(path.parent == ROOT / "lean" and re.fullmatch(r"[A-Za-z][A-Za-z_0-9]*\.lean", path.name),
                f"Unsupported module path {path.relative_to(ROOT)}")
        require(path.stem != AUDIT, "Reserved name for the independent dependency check")
        result[path.stem] = path.read_bytes()
    for name, digest in FROZEN.items():
        require(name in result and sha256(result[name]).hexdigest() == digest,
                f"Frozen digest mismatch for {name}")
    return result


def lean_environment(out):
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0",
            "Lean toolchain mismatch")
    packages = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    pins = {p["name"]: p["rev"] for p in packages}
    require(pins.get("mathlib") == REV and REV in (ROOT / "lakefile.toml").read_text(encoding="utf-8"),
            "Mathlib revision mismatch")
    # The reference is an offline binary cache without a Git checkout.
    # Also pin the cache entrypoint, independently of the project manifest.
    require(sha256((MATHLIB / "Mathlib.olean").read_bytes()).hexdigest() ==
            "46576ded9b86f55600882b512f4b778d35169d33f66907cae53ac679ae6bc829",
            "Unexpected Mathlib.olean in the reference cache")
    libraries = [out, MATHLIB]
    for package in sorted((LAKE / "packages").iterdir()):
        if package.is_dir() and package.name in pins:
            libs = package / ".lake/build/lib/lean"
            require(libs.is_dir(), f"Missing cached package {package.name}")
            libraries.append(libs)
    env = {key: val for key, val in os.environ.items() if not key.upper().startswith(("LEAN", "LAKE"))}
    env["LEAN_PATH"] = os.pathsep.join(map(str, libraries))
    env["PATH"] = os.pathsep.join([str(BIN), env["PATH"]])
    version = subprocess.check_output([LEAN, "--version"], env=env, cwd=out, text=True).strip()
    require(version.startswith("Lean (version 4.19.0,") and "commit 6caaee842e94," in version,
            f"Unexpected compiler {version}")
    return env, version


def lines(code):
    """Strip nested Lean comments while preserving declaration and import boundaries."""
    depth = 0
    for line in code.splitlines():
        text = []
        pos = 0
        while pos < len(line):
            pair = line[pos:pos + 2]
            if depth == 0 and pair == "--":
                break
            if pair == "/-":
                depth += 1
                text.append(" ")
                pos += 2
            elif depth and pair == "-/":
                depth -= 1
                pos += 2
            else:
                if not depth:
                    text.append(line[pos])
                pos += 1
        if words := "".join(text).strip():
            yield words
    require(depth == 0, "Unclosed source comment")


def parse(name, data, modules):
    """Read this project's import lines, public theorem names and print commands."""
    code = data.decode("utf-8-sig")
    if bad := FORBIDDEN.search(code):
        raise ValueError(f"{name}: forbidden token {bad.group()}")
    deps, prints, public, scopes = set(), [], [], []
    for line in lines(code):
        if re.match(r"import\b", line):
            for imp in line.split()[1:]:
                if imp in modules:
                    deps.add(imp)
                else:
                    require(re.fullmatch(r"Mathlib(?:\.[\w']+)*", imp),
                            f"{name}: missing local module or unsupported external import {imp}")
            continue
        if line.startswith("#"):
            match = re.fullmatch(r"#print\s+axioms\s+(\S+)", line)
            require(match, f"{name}: unexpected command {line}")
            prints.append(match[1])
        if match := re.fullmatch(r"namespace\s+(\S+)", line):
            scopes.append(match[1])
        elif re.fullmatch(r"(?:noncomputable\s+)?section(?:\s+\S+)?", line):
            scopes.append("")
        elif re.fullmatch(r"end(?:\s+\S+)?", line):
            require(scopes, f"{name}: unmatched end")
            scopes.pop()
        elif match := re.match(r"(?:theorem|lemma)\s+([^\s:]+)", line):
            theorem = match[1].replace("«", "").replace("»", "")
            public.append(".".join(part for part in scopes + [theorem] if part))
    require(name == "Challenge" or "Challenge" in deps, f"{name}: missing frozen import")
    require(prints or name in {"Challenge", "Update"}, f"{name}: no dependency reports requested")
    if name == "Solution":
        require("HK.exact_cubic" in public, "Solution does not declare HK.exact_cubic")
    return deps, prints, public


def audit(name, output, expected, headline=False):
    """Reject missing, malformed, duplicated or unexpected reports and any diagnostic."""
    reports = [line.strip() for line in output.splitlines() if line.strip()]
    require(len(reports) == len(expected),
            f"{name}: expected {len(expected)} reports, got {len(reports)} output lines")
    if headline:
        require(reports.count(HEADLINE) == 1, f"{name}: missing exact headline dependency report")
    remaining = set()
    for report in reports:
        match = REPORT.fullmatch(report)
        require(match, f"{name}: unrecognized Lean output {report}")
        target, raw = match.groups()
        dependencies = raw.split(", ") if raw else []
        require(set(dependencies) <= ALLOWED and len(dependencies) == len(set(dependencies)),
                f"{name}: invalid dependencies {report}")
        require(target not in remaining, f"{name}: duplicate report for {target}")
        remaining.add(target)
    for target in sorted(expected, key=len, reverse=True):
        matches = [item for item in remaining if item == target or
                   (name != AUDIT and item.endswith("." + target))]
        require(len(matches) == 1, f"{name}: missing or ambiguous report for {target}")
        remaining.remove(matches[0])
    require(not remaining, f"{name}: unrequested reports {remaining}")


def recheck(original):
    latest = sources()
    changed = sorted(m for m in original.keys() | latest.keys() if original.get(m) != latest.get(m))
    require(not changed, f"Sources changed while checking: {', '.join(changed)}")


def build(folder, jobs, note):
    began = time.monotonic()
    src, out, logs = [folder / d for d in ("src", "olean", "logs")]
    for d in (src, out, logs):
        d.mkdir()
    env, version = lean_environment(out)
    data = sources()
    graph, requests, public = {}, {}, []
    for name, content in data.items():
        (src / f"{name}.lean").write_bytes(content)
        graph[name], requests[name], theorems = parse(name, content, data)
        public.extend(theorems)
    require(len(set(public)) == len(public), "Duplicate public declaration names")
    order = list(TopologicalSorter(graph).static_order())
    # Give priority to prerequisites of the longest remaining import chains.
    depth = dict.fromkeys(order, 1)
    for item in reversed(order):
        for parent in graph[item]:
            depth[parent] = max(depth[parent], depth[item] + 1)
    info = {"lean": version, "mathlib": REV, "order": order,
            "sources": {m: {"sha256": sha256(data[m]).hexdigest(), "imports": sorted(graph[m]),
                            "reports": requests[m]} for m in order}}
    (folder / "manifest.json").write_text(json.dumps(info, indent=2), encoding="utf-8")
    note(f"{version}. Building {len(order)} modules with {jobs} workers.")
    sorter = TopologicalSorter(graph)
    sorter.prepare()

    def compile_one(name):
        # Each process reads the same snapshot. Its only writable target is its own module.
        log = logs / f"{name}.log"
        target = out / f"{name}.olean"
        require(not target.exists(), f"{name}: output already present")
        command = [LEAN, "-j", "2", "-DwarningAsError=true", "--root=src",
                   "-o", f"olean/{name}.olean", f"src/{name}.lean"]
        with log.open("xb") as stream:
            result = subprocess.run(command, cwd=folder, env=env, stdin=subprocess.DEVNULL,
                                    stdout=stream, stderr=subprocess.STDOUT)
        text = log.read_text(encoding="utf-8")
        require(result.returncode == 0 and target.stat().st_size > 0,
                f"{name}: Lean exited {result.returncode}. See logs/{name}.log\n{text[:1200]}")
        audit(name, text, requests[name], name == "Solution" or
              (name == AUDIT and "Solution" in data))

    ready, running = [], {}
    finished = 0
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        while sorter.is_active():
            ready.extend(sorter.get_ready())
            ready.sort(key=lambda m: (depth[m], m))
            while ready and len(running) < jobs:
                m = ready.pop()
                running[workers.submit(compile_one, m)] = m
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                module = running.pop(future)
                future.result()
                finished += 1
                sorter.done(module)
                note(f"[{finished}/{len(order)}] {module} passed.")
    # Check every public theorem in one independent import, including helpers
    # without inline #print commands. Also check the exact type against frozen HK.
    audit_source = [f"import {m}" for m in order]
    if "Solution" in data:
        audit_source.append("example : HK.GrowthExponent 3 ∧ ¬ HK.Statement := HK.exact_cubic")
    audit_source.extend(f"#print axioms {t}" for t in public)
    (src / f"{AUDIT}.lean").write_text("\n".join(audit_source) + "\n", encoding="utf-8")
    requests[AUDIT] = public
    compile_one(AUDIT)
    recheck(data)
    for m, original in data.items():
        require((src / f"{m}.lean").read_bytes() == original, f"{m}: build snapshot changed")
    if "Solution" in data:
        note(HEADLINE)
    else:
        note("Solution.lean absent. No headline theorem was verified.")
    note(f"PASS: {finished} modules, {sum(len(requests[m]) for m in data)} inline reports, "
         f"{len(public)} public theorems. Elapsed {time.monotonic() - began:.1f}s.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, choices=range(1, 7), default=3)
    args = parser.parse_args()
    require(Path.cwd() == ROOT and ROOT.name == "AI4math-next", "Run from the project root")
    plain(ROOT)
    build_root = ROOT / "build"
    build_root.mkdir(exist_ok=True)
    plain(build_root)
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    folder = Path(tempfile.mkdtemp(prefix=f"clean-{stamp}-", dir=build_root))
    with (folder / "check.log").open("x", encoding="utf-8") as summary:
        def note(text):
            print(text, file=summary, flush=True)
            print(text, flush=True)
        note(f"Clean build: {folder.relative_to(ROOT)}")
        try:
            build(folder, args.jobs, note)
        except Exception as exc:
            note(f"FAIL: {exc}")
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
