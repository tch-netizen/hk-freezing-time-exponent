import Challenge
import Exponent
import EuclideanHK

/-!
Proposed Euclidean HK targets. The model and first freezing time are exactly
those in EuclideanHK. All times below are witnesses in the original orbit.
-/

namespace HK.Euclidean

/-- Upper bound at a specified dimension and coefficient.
The public targets impose positivity on both parameters. -/
def CubicBound (d : ℕ) (C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ R : ℝ, 0 < R → ∀ x : VectorProfile n d,
    ∃ T : ℕ, first R x T ∧ (T : ℝ) ≤ C * (n : ℝ) ^ 3

/-- Main question. One coefficient works even when d grows with n. -/
def UniformCubic : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → CubicBound d C

/-- Each fixed positive dimension may have its own coefficient. -/
def CubicPerDimension : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℝ, 0 < C ∧ CubicBound d C

/-- All planar inputs, including collinear ones. -/
def PlanarCubic : Prop :=
  ∃ C : ℝ, 0 < C ∧ CubicBound 2 C

/-- A fixed positive saving in the exponent, uniform in dimension. -/
def Subquartic : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
    ∀ d : ℕ, 0 < d → ∀ n : ℕ, 0 < n → ∀ R : ℝ, 0 < R →
      ∀ x : VectorProfile n d, ∃ T : ℕ,
        first R x T ∧ (T : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) - ε)

/-- The type of the existing line lower bound, including prescribed radii. -/
def UniformCubicLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, 0 < n → N₀ ≤ n →
    ∀ d : ℕ, 0 < d → ∀ R : ℝ, 0 < R →
      ∃ x : VectorProfile n d, ∃ T : ℕ, first R x T ∧ c * (n : ℝ) ^ 3 ≤ (T : ℝ)

/-- Two-sided headline. Both conjuncts are obligations. -/
def UniformThetaCubic : Prop :=
  UniformCubic ∧ UniformCubicLower

/-- A finite bound at each size, including all exceptional small sizes. -/
def FiniteWorstCase (d : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ R : ℝ, 0 < R → ∀ x : VectorProfile n d,
    ∃ T : ℕ, first R x T ∧ T ≤ B

/-- The threshold may depend on d and the positive slack. -/
def ExponentUpper (d : ℕ) (α : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
    ∀ R : ℝ, 0 < R → ∀ x : VectorProfile n d, ∃ T : ℕ,
      first R x T ∧ (T : ℝ) ≤ (n : ℝ) ^ (α + δ)

/-- At size n, one radius and one profile suffice, as in HK.SlowInstance. -/
def SlowInstance (d n : ℕ) (β : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ x : VectorProfile n d, ∃ T : ℕ,
    first R x T ∧ (n : ℝ) ^ β ≤ (T : ℝ)

/-- Fixed positive dimension and a lower witness at every sufficiently large size. -/
def GrowthExponent (d : ℕ) (α : ℝ) : Prop :=
  0 < d ∧ FiniteWorstCase d ∧ ExponentUpper d α ∧
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ,
      0 < n → N ≤ n → SlowInstance d n (α - δ)

/-- A fixed-dimensional obstruction. Unbounded ratios alone do not
determine the exponent, so a negative headline also needs GrowthExponent. -/
def UnboundedCubicRatio (d : ℕ) : Prop :=
  0 < d ∧ ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : ℕ, 0 < n ∧ N ≤ n ∧
    ∃ R : ℝ, 0 < R ∧ ∃ x : VectorProfile n d, ∃ T : ℕ,
      first R x T ∧ C * (n : ℝ) ^ 3 < (T : ℝ)

/-- The obstruction and the exact exponent must concern the same fixed dimension. -/
def FailureWithExponent (d : ℕ) (α : ℝ) : Prop :=
  UnboundedCubicRatio d ∧ GrowthExponent d α

#print axioms CubicBound
#print axioms UniformCubic
#print axioms CubicPerDimension
#print axioms PlanarCubic
#print axioms Subquartic
#print axioms UniformCubicLower
#print axioms UniformThetaCubic
#print axioms FiniteWorstCase
#print axioms ExponentUpper
#print axioms SlowInstance
#print axioms GrowthExponent
#print axioms UnboundedCubicRatio
#print axioms FailureWithExponent

end HK.Euclidean
