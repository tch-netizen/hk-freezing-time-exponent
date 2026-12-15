# Freezing time of scalar Hegselmann–Krause dynamics

The worst-case number of synchronous updates grows as **Θ(n³)**. The Lean proof covers every sufficiently large population size for the lower bound and every positive size for the upper bound.

At each update, every person takes the mean opinion of all people within a common listening radius, including themselves. People at precisely the radius count. The first freezing time is the first round whose next update changes no opinion.

[Solution.lean](lean/Solution.lean) proves the following theorem inside namespace `HK`.

```lean
theorem exact_cubic : HK.GrowthExponent 3 ∧ ¬ HK.Statement :=
  Wire.Plan.of_delay Wire.Plan.chain_delay
```

The [frozen model](lean/Challenge.lean) and [exponent definition](lean/Exponent.lean) contain the full quantifiers. The theorem takes no arguments. In particular, a universal quadratic deadline is impossible.

The construction starts with a long chain between two crowds. A new contact near the centre holds the next possible contact open. Each wait is at least quadratic in the family index. An estimate on the remaining excess pull lets the proof repeat this argument with the same constants. The constants are large and are not intended to predict the slowest small examples.

## Verify and read

With Elan, Git and Python 3.11 or newer, run

```sh
python3 scripts/verify.py --sources-only
lake exe cache get
lake build
lake env python3 scripts/verify.py
```

The expected final line is

```text
'HK.exact_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

* [Final report](REPORT_FINAL.md) gives the result, theorem, digests and CI evidence.
* [Proof guide](PROOF_GUIDE.md) maps the argument to the files.
* [Verification instructions](REPRODUCE.md) explain the pinned build and checks.
* [Independent review](REVIEW_FINAL.md) records the kernel replay and statement audit.
* [Clean build evidence](evidence/clean-build.json) lists all reviewed source digests.

This repository records a machine-checked mathematical result. The independent review covers the formalization and verification, with no assessment of publication priority.
