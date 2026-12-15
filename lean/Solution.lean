import Challenge
import Exponent
import Induction

namespace HK

theorem exact_cubic : HK.GrowthExponent 3 ∧ ¬ HK.Statement :=
  Wire.Plan.of_delay Wire.Plan.chain_delay

#print axioms exact_cubic

open Wire Wire.Plan in
/-- The worst-case first freezing time has cubic order. The lower bound
holds at every sufficiently large size with a single positive constant. -/
theorem theta_cubic :
    (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, 0 < n → N₀ ≤ n →
      ∃ R : ℝ, 0 < R ∧ ∃ x : Profile n, ∃ T : ℕ,
        FirstFreeze R x T ∧ c * (n : ℝ)^3 ≤ (T : ℝ)) ∧
    (∀ n : ℕ, 0 < n → ∀ R : ℝ, 0 < R → ∀ x : Profile n,
      ∃ T : ℕ, FirstFreeze R x T ∧ T ≤ 194*n^3) := by
  refine ⟨?_, fun _ hn _ hR x => cubic hn hR x⟩
  obtain ⟨K, hK⟩ := chain_delay
  let D : ℕ := (2*factor)^3*2
  have hA := factor_pos
  have hD : 0 < (D : ℝ) := by unfold D; positivity
  refine ⟨(D : ℝ)⁻¹, inv_pos.mpr hD, factor*(K+1), ?_⟩
  intro n _ hn
  have hfamily : ∀ k : ℕ, K ≤ k → 0 < k → ∃ m : ℕ, 0 < m ∧ m ≤ factor*k ∧
      ∃ R : ℝ, 0 < R ∧ ∃ x : Profile m, ∀ t : ℕ, 2*t ≤ k^3 → ¬ FrozenAt R x t := by
    intro k hk hp
    obtain ⟨hm, hle⟩ := population_bound hp
    refine ⟨population k,hm,hle,1,zero_lt_one,expand (weights k) (initial k),?_⟩
    intro t ht hfix
    exact hK k hk hp t ht ((frozen_expand (weights_pos hp) 1 (initial k) t).mp hfix)
  obtain ⟨R,hR,x,T,hT,hbound⟩ := cubic_lower_transfer hA hfamily n hn
  refine ⟨R,hR,x,T,hT,(inv_mul_le_iff₀ hD).mpr ?_⟩
  exact_mod_cast (show n^3 ≤ D*T from hbound)

#print axioms theta_cubic

end HK
