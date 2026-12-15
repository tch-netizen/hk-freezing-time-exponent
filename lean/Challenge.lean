import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Worst-case freezing time of synchronous scalar Hegselmann–Krause averaging.
The statement uses a single positive radius and includes both endpoints. -/

noncomputable section

namespace HK

/-- An opinion for each labelled agent. Equal values retain their multiplicity. -/
abbrev Profile (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

/-- All agents within the radius, including the observing agent when R is positive. -/
def neighbors (R : ℝ) (x : Profile n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => |x j - x i| ≤ R

/-- Everyone averages using the same old profile. -/
def step (R : ℝ) (x : Profile n) : Profile n :=
  fun i => (∑ j ∈ neighbors R x i, x j) / ((neighbors R x i).card : ℝ)

/-- The initial profile is the profile at time zero. -/
def trajectory (R : ℝ) (x₀ : Profile n) : ℕ → Profile n
  | 0 => x₀
  | t + 1 => step R (trajectory R x₀ t)

/-- Every opinion is unchanged by the next simultaneous update. -/
def FrozenAt (R : ℝ) (x₀ : Profile n) (t : ℕ) : Prop :=
  trajectory R x₀ (t + 1) = trajectory R x₀ t

/-- The conjectured uniform quadratic upper bound. -/
def Statement : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ n : ℕ, 0 < n →
    ∀ R : ℝ, 0 < R →
    ∀ x₀ : Profile n, ∃ t : ℕ, t ≤ C * n ^ 2 ∧ FrozenAt R x₀ t

end HK
