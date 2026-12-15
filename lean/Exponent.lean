import Challenge
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Proposed worst-case exponent. All clocks refer to the frozen HK model. -/

namespace HK

/-- Exact first fixed step. A witness includes actual termination. -/
def FirstFreeze {n : ℕ} (R : ℝ) (x₀ : Profile n) (T : ℕ) : Prop :=
  FrozenAt R x₀ T ∧ ∀ t : ℕ, t < T → ¬ FrozenAt R x₀ t

/-- Every population size has a finite worst-case time, including small sizes. -/
def FiniteWorstCase : Prop :=
  ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ R : ℝ, 0 < R →
    ∀ x₀ : Profile n, ∃ T : ℕ, FirstFreeze R x₀ T ∧ T ≤ B

/-- For each positive slack the bound holds eventually, uniformly in the instance. -/
def ExponentUpper (α : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
    ∀ R : ℝ, 0 < R → ∀ x₀ : Profile n, ∃ T : ℕ,
      FirstFreeze R x₀ T ∧ (T : ℝ) ≤ (n : ℝ) ^ (α + δ)

/-- A lower-bound instance at a specified size. -/
def SlowInstance (n : ℕ) (β : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ x₀ : Profile n, ∃ T : ℕ,
    FirstFreeze R x₀ T ∧ (n : ℝ) ^ β ≤ (T : ℝ)

/-- Sharp upper growth exponent with witnesses at arbitrarily large sizes. -/
def WorstCaseExponent (α : ℝ) : Prop :=
  FiniteWorstCase ∧ ExponentUpper α ∧
  ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n : ℕ,
    0 < n ∧ N ≤ n ∧ SlowInstance n (α - δ)

/-- Stronger version requiring witnesses at every sufficiently large size. -/
def GrowthExponent (α : ℝ) : Prop :=
  FiniteWorstCase ∧ ExponentUpper α ∧
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ,
    0 < n → N ≤ n → SlowInstance n (α - δ)

/-- A constant-factor lower bound for the preferred quadratic branch. -/
def QuadraticLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
    ∃ R : ℝ, 0 < R ∧ ∃ x₀ : Profile n, ∃ T : ℕ,
      FirstFreeze R x₀ T ∧ c * (n : ℝ) ^ 2 ≤ (T : ℝ)

/-- Preferred numerical headline, including both sharp bounds and exponent claims. -/
def ExactQuadratic : Prop :=
  HK.Statement ∧ QuadraticLower ∧ WorstCaseExponent 2 ∧ GrowthExponent 2

#print axioms FirstFreeze
#print axioms FiniteWorstCase
#print axioms ExponentUpper
#print axioms SlowInstance
#print axioms WorstCaseExponent
#print axioms GrowthExponent
#print axioms QuadraticLower
#print axioms ExactQuadratic

end HK
