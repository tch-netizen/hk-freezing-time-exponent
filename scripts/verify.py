"""Check the pinned sources, then verify three theorem types and their axiom reports."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tomllib


ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN = "leanprover/lean4:v4.19.0"
REV = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
DIGESTS = {
    "Challenge": "6d0c336150a42da02b25e1eb65deb58007cc078975e7d5fef59f5b2f1ac62553",
    "Exponent": "67a910dbccea8584f61e2660f1ec0c6b7f60a7d2ac68a0173be64d74042bc47a",
    "Fallback": "578b3381a4e07287be6d39f55d5c12c46405dd9d137f438299abab820f6a7818",
}
FORBIDDEN = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|axioms?Of|native_decide|implemented_by|extern|unsafe|"
    r"skipKernelTC|addDeclWithoutChecking|opaque|run_cmd|run_tac|elab|elab_rules|macro|"
    r"macro_rules|initialize|builtin_initialize|setEnv|modifyEnv|addDecl|ofReduceBool|"
    r"ofReduceNat|evalConst|mkSorry)\b", re.IGNORECASE
)
HEADLINES = ("HK.exact_cubic", "HK.theta_cubic", "HK.Euclidean.cubic_lower")
EXPECTED = [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for name in HEADLINES]


def require(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(message)


def sources() -> list[str]:
    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    manifest = json.loads((ROOT / "lake-manifest.json").read_bytes())
    require((ROOT / "lean-toolchain").read_text().strip() == TOOLCHAIN, "Wrong Lean version")
    for packages in [manifest["packages"], config["require"]]:
        libs = [lib for lib in packages if lib["name"] == "mathlib"]
        require(len(libs) == 1 and libs[0]["rev"] == REV, "Wrong Mathlib pin")
        lib = libs[0]
        require(lib.get("git", lib.get("url")) ==
                "https://github.com/leanprover-community/mathlib4.git", "Wrong Mathlib source")
    for name, expected in DIGESTS.items():
        path = ROOT / "lean" / (name + ".lean")
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        require(digest == expected, f"{path.name} digest mismatch")
        print(f"{digest}  lean/{path.name}")
    files = sorted((ROOT / "lean").rglob("*.lean"))
    modules = sorted(p.stem for p in files)
    for required in ("Solution", "EuclideanHK"):
        require(required in modules, f"Missing {required}.lean")
    require(sorted(config["lean_lib"][0]["roots"]) == modules, "Check Lake roots")
    for path in files:
        require(not path.is_symlink() and path.parent == ROOT / "lean" and
                bool(re.fullmatch(r"[A-Za-z][A-Za-z_0-9]*", path.stem)), "Bad module path")
        source = path.read_text(encoding="utf-8-sig")
        if bad := FORBIDDEN.search(source):
            raise SystemExit(f"{path.name} forbidden token {bad.group()}")
        require(path.stem == "Challenge" or "import Challenge" in source.splitlines(),
                f"{path.name} missing frozen definitions")
        for line in source.splitlines():
            command = line.strip()
            if command.startswith("#"):
                require(bool(re.fullmatch(r"#print axioms \S+", command)), f"{path.name} command")
            if command.startswith("set_option"):
                require(bool(re.fullmatch(r"set_option maxHeartbeats \d+ in", command)),
                        f"{path.name} unexpected option")
            if command.startswith("import "):
                for item in command.split()[1:]:
                    require(item in modules or item == "Mathlib" or item.startswith("Mathlib."),
                            f"{path.name} unexpected import {item}")
    print(f"{len(modules)} project modules checked. Mathlib {REV}")
    return modules


def probe(modules: list[str]) -> None:
    command = ["lean", "-j", "2", "-DwarningAsError=true", "--stdin"]
    code = "\n".join("import " + m for m in modules) + """

example : HK.GrowthExponent 3 ∧ ¬ HK.Statement := @HK.exact_cubic

example :
    (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, 0 < n → N₀ ≤ n →
      ∃ R : ℝ, 0 < R ∧ ∃ x : HK.Profile n, ∃ T : ℕ,
        HK.FirstFreeze R x T ∧ c * (n : ℝ)^3 ≤ (T : ℝ)) ∧
    (∀ n : ℕ, 0 < n → ∀ R : ℝ, 0 < R → ∀ x : HK.Profile n,
      ∃ T : ℕ, HK.FirstFreeze R x T ∧ T ≤ 194*n^3) := @HK.theta_cubic

example :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, 0 < n → N₀ ≤ n →
      ∀ d : ℕ, 0 < d → ∀ ρ : ℝ, 0 < ρ →
        ∃ y : Fin n → EuclideanSpace ℝ (Fin d), ∃ T : ℕ,
          HK.Euclidean.first ρ y T ∧ c * (n : ℝ)^3 ≤ (T : ℝ) :=
  @HK.Euclidean.cubic_lower

"""
    code += "".join(f"#print axioms {name}\n" for name in HEADLINES)
    result = subprocess.run(command, input=code.encode(), cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    report = result.stdout.decode("utf-8").strip()
    print(report)
    require(result.returncode == 0 and report.splitlines() == EXPECTED,
            "Scalar or Euclidean theorem verification failed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    names = sources()
    if not args.sources_only:
        probe(names)
