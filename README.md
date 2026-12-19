# Freezing time of Hegselmann–Krause dynamics

On the line, the worst-case number of synchronous updates grows as **Θ(n³)**. In every positive Euclidean dimension it lies between **Ω(n³)** and **$O(n^{7/2})$**, with a uniform upper bound of $116816 n^{7/2}$. The same lower-bound constant works at every sufficiently large population size, in every dimension and at every prescribed positive radius.

[Read the paper](paper/main.pdf) or [build it from source](paper/README.md). In dimensions two and higher, the [upper bound proved here](highdim/README.md) leaves a gap between the exponents $3$ and $7/2$.

At each update, every person takes the mean opinion of all people within a common listening radius, including themselves. People at precisely the radius count. The first freezing time is the first round whose next update changes no opinion.

[Solution.lean](lean/Solution.lean) proves the following theorem inside namespace `HK`.

```lean
theorem exact_cubic : HK.GrowthExponent 3 ∧ ¬ HK.Statement :=
  Wire.Plan.of_delay Wire.Plan.chain_delay
```

The [frozen model](lean/Challenge.lean) and [exponent definition](lean/Exponent.lean) contain the full quantifiers. The theorem takes no arguments. In particular, a universal quadratic deadline is impossible.

`HK.theta_cubic` in the same file states the scalar bounds together. Some profiles need at least a fixed positive multiple of n³ updates for every sufficiently large n. Every scalar profile with n ≥ 1 freezes by 194n³.

[EuclideanHK.lean](lean/EuclideanHK.lean) proves `HK.Euclidean.cubic_lower`. Mapping scalar opinions to a coordinate line and scaling distances with the radius preserves neighbour sets, every update and the exact first freezing time. The model allows coincident opinions and collinear profiles. For the dimension-independent upper bound and its separate verification instructions, see [highdim](highdim/README.md).

The construction starts with a long chain between two crowds. A new contact near the centre holds the next possible contact open. Each wait is at least quadratic in the family index. An estimate on the remaining excess pull lets the proof repeat this argument with the same constants. The constants are large and are not intended to predict the slowest small examples.

**Proof history.** The [original argument](CUBIC_ARGUMENT.md) and the [Round 6 report](REPORT_ROUND6.md) describe the cubic lower bound on the line as unfinished. [Round 7](REPORT_ROUND7.md) completed the induction. The resulting lemma [`chain_delay`](lean/Induction.lean) supplies the lower bound in [the final scalar proof](lean/Solution.lean).

## Verify and read

With Elan, Git and Python 3.11 or newer, run

```sh
python3 scripts/verify.py --sources-only
lake exe cache get
lake build
lake env python3 scripts/verify.py
```

The verifier checks all three theorem types without hypotheses. Its final lines are

```text
'HK.exact_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'HK.theta_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'HK.Euclidean.cubic_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

* [Original scalar report](REPORT_FINAL.md) gives the first release's theorem, digests and CI evidence.
* [Proof guide](PROOF_GUIDE.md) maps the argument to the files.
* [Verification instructions](REPRODUCE.md) explain the pinned build and checks.
* [Independent review](REVIEW_FINAL.md) records the original scalar kernel replay and statement audit.
* [Clean build evidence](evidence/clean-build.json) records the source digests for that earlier review. Current checks run in [CI](.github/workflows/verify.yml).

This repository records a machine-checked mathematical result. The independent review covers the formalization and verification, with no assessment of publication priority.

## Numerical illustration only

With Node.js, run `node scripts/replay_wire.js` from the repository root. The [replay](scripts/replay_wire.js) calls the [binary64 simulator](scripts/wire.js) and prints five JSON lines. The [saved observations](evidence/wire.jsonl) include every recorded activation. See [the field guide and replay check](REPRODUCE.md#numerical-illustration-only).

These runs use a separate small-parameter family. Each stops when the chain leaves the monitored pattern of contacts. The exit round does **not** measure the first freezing time. Lean uses neither the scripts nor the data.
