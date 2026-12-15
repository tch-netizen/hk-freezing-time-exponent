import Challenge
import Exponent

namespace HK

/-- A fixed positive coefficient can be absorbed by any positive exponent slack. -/
private theorem absorb_coeff {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C ≤ (n : ℝ) ^ δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ δ⁻¹)
  refine ⟨N, fun n hn => ?_⟩
  calc
    C = (C ^ δ⁻¹) ^ δ := (Real.rpow_inv_rpow hC.le hδ.ne').symm
    _ ≤ (n : ℝ) ^ δ :=
      Real.rpow_le_rpow (Real.rpow_nonneg hC.le _)
        (hN.le.trans (Nat.cast_le.mpr hn)) hδ.le

/-- The first freezing time is no later than the time furnished by the
uniform quadratic bound. -/
theorem upper_of_statement (h : Statement) (hf : FiniteWorstCase) :
    ExponentUpper 2 := by
  obtain ⟨C, hC, htime⟩ := h
  intro δ hδ
  obtain ⟨N, hN⟩ := absorb_coeff (Nat.cast_pos.mpr hC) hδ
  refine ⟨N, ?_⟩
  intro n hn hNn R hR x
  obtain ⟨_, hall⟩ := hf n hn
  obtain ⟨T, hT, _⟩ := hall R hR x
  obtain ⟨t, ht, hfix⟩ := htime n hn R hR x
  have hmin : T ≤ t := le_of_not_gt fun hlt => hT.2 t hlt hfix
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨T, hT, ?_⟩
  calc
    (T : ℝ) ≤ (C : ℝ) * (n : ℝ)^2 := by exact_mod_cast hmin.trans ht
    _ ≤ (n : ℝ)^δ * (n : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (hN n hNn) (sq_nonneg _)
    _ = (n : ℝ) ^ ((2 : ℝ) + δ) := by
      rw [Real.rpow_add hn', Real.rpow_two, mul_comm]

/-- The lower estimate with exponent slack follows from the constant-factor one. -/
theorem lower_of_quadratic (hl : QuadraticLower) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ,
      0 < n → N ≤ n → SlowInstance n (2 - δ) := by
  obtain ⟨c, hc, N, hslow⟩ := hl
  intro δ hδ
  obtain ⟨M, hM⟩ := absorb_coeff (inv_pos.mpr hc) hδ
  refine ⟨max N M, ?_⟩
  intro n hn hsize
  obtain ⟨R, hR, x, T, hT, hlow⟩ := hslow n hn (max_le_iff.mp hsize).1
  refine ⟨R, hR, x, T, hT, le_trans ?_ hlow⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb := hM n (max_le_iff.mp hsize).2
  have hinv : ((n : ℝ)^δ)⁻¹ ≤ c := by
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hc) hb
  rw [Real.rpow_sub hn', Real.rpow_two, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)

/-- Constant-factor bounds give upper and lower exponent estimates at
every sufficiently large size, with an actual first freezing time. -/
theorem growth_of_bounds (h : Statement) (hf : FiniteWorstCase)
    (hl : QuadraticLower) : GrowthExponent 2 :=
  ⟨hf, upper_of_statement h hf, lower_of_quadratic hl⟩

/-- Witnesses at all sufficiently large sizes also give arbitrarily large witnesses. -/
theorem worst_of_growth {α : ℝ} (h : GrowthExponent α) : WorstCaseExponent α := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro δ hδ N
  obtain ⟨M, hM⟩ := h.2.2 δ hδ
  exact ⟨max N M + 1, by omega, by omega, hM _ (by omega) (by omega)⟩

/-- Conditional assembly of the two sharp bounds and both exponent formulations. -/
theorem exact_of_bounds (h : Statement) (hf : FiniteWorstCase)
    (hl : QuadraticLower) : ExactQuadratic := by
  have hg := growth_of_bounds h hf hl
  exact ⟨h, hl, worst_of_growth hg, hg⟩

#print axioms upper_of_statement
#print axioms lower_of_quadratic
#print axioms growth_of_bounds
#print axioms worst_of_growth
#print axioms exact_of_bounds

end HK
