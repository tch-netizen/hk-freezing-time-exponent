import Challenge
import Lower
import ExponentBridge

namespace HK

theorem slow_all_sizes :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n → SlowInstance n (2 - δ) :=
  lower_of_quadratic quadratic_lower

theorem growth_two_iff : GrowthExponent 2 ↔ ExponentUpper 2 :=
  ⟨fun h => h.2.1, fun hu => ⟨finite_worst_case, hu, slow_all_sizes⟩⟩

theorem exact_quadratic_iff : ExactQuadratic ↔ Statement :=
  ⟨fun h => h.1, fun h => exact_of_bounds h finite_worst_case quadratic_lower⟩

#print axioms slow_all_sizes
#print axioms growth_two_iff
#print axioms exact_quadratic_iff

end HK
