import Challenge
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Proposed fallback for review. The exponent is real and the saving is uniform. -/
namespace HK

def Subcubic : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 0 < n →
    ∀ R : ℝ, 0 < R →
    ∀ x₀ : Profile n, ∃ t : ℕ,
      (t : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) - ε) ∧ FrozenAt R x₀ t

#print axioms Subcubic

end HK
