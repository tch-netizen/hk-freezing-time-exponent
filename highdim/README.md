# Freezing in every Euclidean dimension

**Every synchronous Hegselmann–Krause profile with $n\ge1$ labels freezes within $116816\,n^{7/2}$ rounds.** This upper bound uses one constant for every dimension and every common positive radius. In positive dimensions the cubic lower bound from the [line embedding](../lean/EuclideanHK.lean) still applies.

The gap between the exponents $3$ and $7/2$ remains open here, including in the plane. [Martinsson, Theorem 1.1](https://arxiv.org/pdf/1501.02183v1#page=2) gives the previous dimension-independent $O(n^4)$ estimate. [Ye and Goel, pp. 2–3](https://arxiv.org/pdf/2612.23998v1#page=2) give a cubic lower bound on the line, explain its extension to higher dimensions and conjecture that the order is cubic there.

## Precise model

Each agent has a label and an opinion in $\mathbb R^d$. In a single round all agents simultaneously replace their opinions by the arithmetic mean of the old opinions at Euclidean distance **at most** $R$ from their own. The listener set includes the agent itself. Each label counts once, even if many agents share an opinion. Freezing time is the least $T\ge0$ for which the complete labelled profile at $T+1$ agrees with that at $T$. An unchanged graph is insufficient.

For example, with radius one, place one label at $(0,0)$ and two at $(1,0)$. The closed-ball rule includes both copies. Everyone moves to $(2/3,0)$, so the first fixed time is $1$. The proof does not require the initial graph to be connected or any bound on its diameter.

## Lean statements

[HDResult](lean/HDResult.lean) imports the [approved targets](lean/HighDimChallenge.lean). The model is imported from the original [EuclideanHK](../lean/EuclideanHK.lean) without modification. The principal declarations in namespace `HK.Euclidean` are

```lean
theorem seven_halves :
    ∀ d : ℕ, ∀ n : ℕ, 0 < n → ∀ R : ℝ, 0 < R → ∀ x : VectorProfile n d,
      ∃ T : ℕ, first R x T ∧ (T : ℝ) ≤ 116816 * (n : ℝ)^((7 : ℝ)/2)

theorem subquartic : Subquartic

theorem freezing_bounds : UniformCubicLower ∧ Subquartic
```

The displayed signatures omit proof terms. The uniform saving in `subquartic` is $\varepsilon=1/2$. The lower bound quantifies over every sufficiently large population size, every positive dimension and every prescribed positive radius.

If the final groups have sizes $m_1,\dots,m_s$ and $M=\sum_g m_g^2$, `terminal_bound` gives the more informative estimate

$$T\le n+116815\,M\sqrt{nM}.$$

Thus small final groups can improve the order. A separate argument gives $T\le633n^3$ whenever the input lies in a ball of radius $R\sqrt n$, even if the final group contains all $n$ labels. See [the proof guide](PROOF_GUIDE.md) for the estimates and their Lean modules.

## Reproduce from the repository root

Use Git, Elan and Python 3.11 or newer. The pins are Lean 4.19.0 and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. In a fresh checkout run

```sh
python3 -B highdim/verify_highdim.py --sources-only
lake exe cache get
lake env python3 -B -u highdim/verify_highdim.py --jobs 3
```

The dedicated [verifier](verify_highdim.py) preserves the original Lake targets. It snapshots the 104 original and 37 new Lean sources in a fresh directory under `build/` and compiles them in dependency order. Only external dependencies need a pre-existing cache. Use `--jobs 1` to reduce peak memory.

[HDAudit](lean/HDAudit.lean) expands the model, checks quantifier order and uses `@` to expose implicit arguments. The verifier also repeats the checks in a new Lean process that imports the resulting objects. For each of the eleven reported theorems it requires exactly the standard dependencies. In particular,

```text
'HK.Euclidean.subquartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'HK.Euclidean.seven_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
'HK.Euclidean.terminal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'HK.Euclidean.freezing_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [high-dimensional workflow](../.github/workflows/highdim.yml) is separate from the [original scalar workflow](../.github/workflows/verify.yml). No paper, numerical trajectory, or HK-specific literature result is a proof input. The formalization and proof development were produced by OpenAI Codex agents under the project author's direction.
