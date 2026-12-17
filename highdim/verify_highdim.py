"""Build both source trees into a fresh directory. Run under lake env."""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
HIGH = ROOT / "highdim" / "lean"
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "scripts"))
import verify as original  # reuse the scalar release's digest and pin checks

FROZEN = {
    "EuclideanHK": "eeb0993236219ba667feb79865833e003236bd12886ebf3a515b957953e6cbbc",
    "HighDimChallenge": "a2269eb6345e705163c731b2f5bd97faa0f56b83a95ecfca6674144aa88c7ac7",
    "HighDimSanity": "4e346d286917a74d995f174ac6269f894ad754d9c9b5baeb68af91ab76eede24",
}
EXTRA = re.compile(
    r"\b(instance|infix|infixl|infixr|postfix|prefix|notation|alias|syntax|axiomatize|"
    r"set_option|compile_inductive|declare_syntax_cat|run_elab|deriving|local_instance|"
    r"export|attribute|command_elab|term_elab|tactic_extension)\b"
)
HEADS = (
    "HK.Euclidean.subquartic",
    "HK.Euclidean.seven_halves",
    "HK.Euclidean.terminal_bound",
    "HK.Euclidean.freezing_bounds",
    "HK.Euclidean.HD.concentration_time",
    "HK.Euclidean.HD.small_groups_time",
    "HK.Euclidean.HD.ball_first",
    "HK.Euclidean.HD.wake_time",
    "HK.Euclidean.cubic_lower",
    "HK.theta_cubic",
    "HK.exact_cubic",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'(.+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)")
require = original.require


def collect():
    scalar = original.sources()
    require(len(scalar) == 104, "Unexpected scalar source count")
    files = {m: ROOT / "lean" / (m + ".lean") for m in scalar}
    require(HIGH.is_dir() and not HIGH.is_symlink(), "Missing highdim/lean")
    for p in sorted(HIGH.rglob("*.lean")):
        require(p.is_file() and not p.is_symlink() and p.parent == HIGH and
                re.fullmatch(r"HD[A-Za-z0-9]+|HighDimChallenge|HighDimSanity", p.stem)
                and p.stem not in files, f"Bad or duplicate module {p.name}")
        files[p.stem] = p
    data = {m: p.read_bytes() for m, p in files.items()}
    for m, pin in FROZEN.items():
        require(m in data and hashlib.sha256(data[m]).hexdigest() == pin, f"Digest mismatch {m}")
        print(pin, files[m].relative_to(ROOT).as_posix())
    require({"HDResult", "HDAudit"} <= set(data), "Missing theorem or audit")
    graph, requests = {}, {}
    for m, buf in data.items():
        source = buf.decode("utf-8-sig")
        if bad := original.FORBIDDEN.search(source):
            raise SystemExit(f"{m} forbidden token {bad.group()}")
        if m not in scalar:
            require("import Challenge" in source.splitlines(), f"{m} missing frozen import")
            require(not EXTRA.search(source), f"{m} unexpected language extension")
        deps, reports = set(), []
        for line in map(str.strip, source.splitlines()):
            if line.startswith("import "):
                for item in line.split()[1:]:
                    if item in data:
                        deps.add(item)
                    else:
                        require(re.fullmatch(r"Mathlib(?:\.[\w']+)*", item),
                                f"{m} unexpected import {item}")
            if line.startswith("#"):
                match = re.fullmatch(r"#print\s+axioms\s+(\S+)", line)
                require(match, f"{m} unexpected command")
                reports.append(match[1])
        require(m in ("Challenge", "Update") or reports, f"{m} missing reports")
        graph[m], requests[m] = deps, reports
    require(requests["HDAudit"] == list(HEADS), "Incomplete audit")
    reachable = {"HDAudit"}
    for m in reversed(list(TopologicalSorter(graph).static_order())):
        if m in reachable:
            reachable.update(graph[m])
    require(set(files) - set(scalar) <= reachable, "Unconnected high-dimensional module")
    print(f"{len(files) - len(scalar)} high-dimensional modules. Total {len(files)}.")
    return files, data, graph, requests


def check_output(name, output, expected, exact=False):
    lines = re.sub(r",\r?\n +", ", ", output.strip()).splitlines()
    require(len(lines) == len(expected), f"{name} unexpected diagnostics\n{output[:2000]}")
    for line, target in zip(lines, expected):
        match = REPORT.fullmatch(line)
        require(match, f"{name} unexpected output {line}")
        key, raw = match.groups()
        require(key == target or (not exact and key.endswith("." + target)),
                f"{name} wrong report {key}")
        deps = [] if not raw else raw.split(", ")
        require(set(deps) <= ALLOWED and len(set(deps)) == len(deps),
                f"{name} disallowed dependency {line}")
        if exact:
            require(raw == "propext, Classical.choice, Quot.sound", f"Unexpected report {line}")
            print(line, flush=True)


def build(jobs):
    files, data, graph, requests = collect()
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip()
    require(version.startswith("Lean (version 4.19.0,") and "commit 6caaee842e94," in version,
            f"Compiler mismatch {version}")
    print(version)
    base = ROOT / "build"
    base.mkdir(exist_ok=True)
    require(not base.is_symlink(), "Unexpected build link")
    work = Path(tempfile.mkdtemp(dir=base, prefix="hd-"))
    src, out = work / "src", work / "olean"
    src.mkdir()
    out.mkdir()
    require(not list(out.iterdir()), "Expected empty output")
    for m, buf in data.items():
        (src / (m + ".lean")).write_bytes(buf)
    env = os.environ.copy()
    libraries = [str(out)]
    for entry in env.get("LEAN_PATH", "").split(os.pathsep):
        if entry:
            p = Path(entry).resolve()
            if p != (ROOT / ".lake/build/lib/lean").resolve() and p not in (ROOT, HIGH, ROOT/"lean"):
                libraries.append(str(p))
    require(len(libraries) > 1, "Use lake env to expose the dependencies")
    env["LEAN_PATH"] = os.pathsep.join(libraries)
    cmd = ["lean", "-j", "2", "-DwarningAsError=true"]

    def run(args, name, expected, text=None):
        result = subprocess.run(cmd + args, cwd=ROOT, env=env,
                                input=text, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = result.stdout.decode("utf-8")
        require(result.returncode == 0, f"{name} failed\n{log[:5000]}")
        check_output(name, log, expected, text is not None)

    def compile_module(m):
        target = out / (m + ".olean")
        require(not target.exists(), f"Stale output for {m}")
        run(["--root=" + str(src), "-o", str(target), str(src / (m + ".lean"))],
            m, requests[m])
        require(target.stat().st_size > 0, f"No output for {m}")

    order = list(TopologicalSorter(graph).static_order())
    depths = dict.fromkeys(order, 1)
    for name in reversed(order):
        for parent in graph[name]:
            depths[parent] = max(depths[parent], depths[name] + 1)
    sorter = TopologicalSorter(graph)
    sorter.prepare()
    ready, running, done = [], {}, 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while sorter.is_active():
            ready.extend(sorter.get_ready())
            ready.sort(key=lambda m: (depths[m], m))
            while ready and len(running) < jobs:
                m = ready.pop()
                running[pool.submit(compile_module, m)] = m
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                m = running.pop(future)
                future.result()
                done += 1
                sorter.done(m)
                print(f"[{done}/{len(files)}] {m}", flush=True)
    # Import every object in an independent process. Repeat the type probes
    # directly so that the audit checks the objects that were just written.
    probe = "\n".join("import " + m for m in order) + "\n"
    probe += "\n".join(line for line in data["HDAudit"].decode("utf-8").splitlines()
                       if not line.startswith("import ")) + "\n"
    run(["--stdin"], "fresh import", HEADS, probe.encode("utf-8"))
    require(all(buf == files[m].read_bytes() == (src / (m + ".lean")).read_bytes()
                for m, buf in data.items()), "Source changed during build")
    print(f"PASS: {done} modules, {sum(map(len, requests.values()))} inline reports, "
          f"{len(HEADS)} fresh reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=3, choices=range(1, 5))
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    require(Path.cwd() == ROOT, "Run from the repository root")
    if args.sources_only:
        collect()
    else:
        build(args.jobs)
