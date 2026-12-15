# Independent review of the cubic freezing-time theorem

**Verdict — PASS on all four checks.** The project proves the stated result for synchronous scalar Hegselmann–Krause averaging. The reviewed source hashes are recorded in [the build evidence](evidence/clean-build.json). I checked the Lean sources, compiled declarations and build records independently of the explanatory notes.

## 1. Theorem and mathematical scope — PASS

[Solution.lean](lean/Solution.lean#L7) contains the unique project theorem with the exact requested type.

```lean
theorem HK.exact_cubic : HK.GrowthExponent 3 ∧ ¬ HK.Statement :=
  HK.Wire.Plan.of_delay HK.Wire.Plan.chain_delay
```

I elaborated the target separately with only `Exponent` imported. The stored theorem type matched that expression structurally after removal of annotations. Lean reported a theorem with no universe parameters and no leading binders. An independent example also accepted `@HK.exact_cubic` directly.

The model uses one real opinion per label in `Fin n`. The closed-radius test preserves multiplicities and includes the observer for every positive radius, so every average has a positive denominator. All coordinates use the same preceding profile. Time starts at zero and freezing means equality with the very next profile.

I checked the expanded quantifiers in Lean by definitional equality. Every positive size has a finite uniform bound on actual first freezing times. For every real δ > 0, all sufficiently large sizes have both a uniform upper bound of n^(3+δ) and an instance with first time at least n^(3−δ). The lower quantifier covers **every** such size. The second conjunct rules out one positive natural constant C giving a deadline C n² for all positive sizes, radii and profiles.

## 2. Frozen definitions and module identity — PASS

| Source | Verified SHA-256 |
| --- | --- |
| [Challenge.lean](lean/Challenge.lean) | `6d0c336150a42da02b25e1eb65deb58007cc078975e7d5fef59f5b2f1ac62553` |
| [Exponent.lean](lean/Exponent.lean) | `67a910dbccea8584f61e2660f1ec0c6b7f60a7d2ac68a0173be64d74042bc47a` |

Both hashes match the specified values. `Solution` imports both modules directly. Lean assigned `neighbors`, `step`, `trajectory`, `FrozenAt` and `Statement` to `Challenge`, and `FirstFreeze` and `GrowthExponent` to `Exponent`. The compiled import lists matched the sources. I found no substitute definition, competing module in the dependency search path, or notation or instance overriding the target.

## 3. Axioms, proof integrity and bridges — PASS

The independent probe and both build checks agreed.

```text
'HK.exact_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

I scanned all 103 project sources, including the 18 outside the import closure of `Solution`. There were no proof holes, new axioms, opaque stand-ins, native proof shortcuts, foreign implementations, unsafe declarations, custom elaborators or kernel-check bypasses. The five option changes raise local heartbeat limits.

I separately replayed 2,262 distinct logical declarations, including private helpers, against an environment containing only the external imports. I used Lean's replay algorithm with the checked `Kernel.Environment.addDeclCore` interface to preserve module-qualified private names. The kernel accepted the declarations. Their combined axiom set was the same three listed above. The headline traversal reached 1,805 project declarations.

The compiled files include 168 compiler-generated unsafe or partial implementation records, even for recursion in the frozen model. Replay required none of them. No unsafe or partial declaration occurred in the theorem's logical dependencies. The 12 opaque dependencies were Lean's identity function and 11 standard Mathlib wrappers for real operations and neighbourhoods. These have bodies and supply no project premise.

### Checks on potential gaps

- [Finite.lean](lean/Finite.lean#L48) proves existence before taking a minimum. `FirstFreeze` requires a fixed step and excludes every earlier fixed step. [Counting.lean](lean/Counting.lean#L88) gives T ≤ 194 n³. There is no default value for a nonterminating trajectory.
- [Induction.lean](lean/Induction.lean#L39) proves the delay for k ≥ 2 and every t with 2t ≤ k³. The induction covers both ordinary updates and contacts. It derives movement from positive endpoint pressure on the actual trajectory. It requires no promise that a future contact occurs. This discharges the hypothesis of [`of_delay`](lean/Plan.lean#L113).
- [Weighted.lean](lean/Weighted.lean#L63) proves that expanding positive integer weights into labelled agents commutes with the updates and reflects freezing. The construction uses radius one and a positive population bounded by A k for a fixed positive A.
- [CubicTransfer.lean](lean/CubicTransfer.lean#L42) chooses k = ⌊N/A⌋. [Padding.lean](lean/Padding.lean#L98) adds a separated fixed block and preserves the exact first time. Thus N³ ≤ D T for every sufficiently large N, with D = 2(2A)³. For a proposed quadratic deadline, minimality gives T ≤ C N². Choosing N > D C beyond the threshold yields a contradiction.

## 4. Clean build and pins — PASS

I audited [the clean-build script](scripts/cleancheck.py) and the recorded run `clean-20261215T113552Z-aqcnenjk`. Each run creates empty project output directories, uses a fresh source snapshot, orders local imports before dependents and treats warnings as errors. All 103 current files matched the snapshot byte for byte, the manifest hashes and the published evidence. The Lake roots, completion order, compiled files and individual logs agreed. I verified 528 inline reports and the separate audit of all 514 public theorems.

I verified Lean 4.19.0 (`6caaee842e94`), the clean Mathlib checkout at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and the inherited revision pins. The script's top-level Mathlib digest alone would leave individual imports unchecked. I recomputed 6,641 source-derived cache keys and compared all 6,641 separately extracted dependency objects byte for byte with the cache used in the build.

The full compilation was the recorded clean run. My independent checks included the kernel replay above and fresh compilations of `Challenge`, `Exponent` and `Solution`. All three produced matching object hashes. This review relies on the pinned Lean toolchain and permitted dependency cache. It makes no claim about priority or novelty.
