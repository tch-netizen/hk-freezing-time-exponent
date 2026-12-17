import Challenge
import HighDimChallenge
import HDConcentration

/-!
A uniform bound for the first fixed round in Euclidean HK.
All constants are independent of dimension. Use the quadratic dependence
on the free parameter in budget_size to improve the coefficient.
-/
namespace HK.Euclidean.HD

variable {n d : ℕ}

theorem tuned_bound (hn : 1 ≤ (n:ℝ)) (x : VectorProfile n d)
    (T : ℕ) (h : ∀ t, t < T → ¬ fixed 1 x t) :
    (T:ℝ) ≤ n + 116815 * Real.sqrt ((n:ℝ) * volume (orbit 1 x T)) *
      volume (orbit 1 x T) := by
  let M := volume (orbit 1 x T)
  let p := Real.sqrt ((n:ℝ) * M)
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have hM : (n:ℝ) ≤ M := volume_lower _
  have hr : (n:ℝ) ≤ p := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (mul_nonneg hp.le (hp.le.trans hM)),sq]
    exact mul_le_mul_of_nonneg_left hM hp.le
  have hs : p^2 = (n:ℝ) * M := Real.sq_sqrt (mul_nonneg hp.le (hp.le.trans hM))
  have hq : (n:ℝ) ≤ 13 * p := by linarith only [hr,hp]
  have hb := budget_size hn hq x T h
  change ((T:ℝ)-n) * (13*p) ≤ 783104 * (n:ℝ) * M^2 +
    4352*(13*p)^2*(M - volume x) at hb
  change (T:ℝ) ≤ n + 116815*p*M
  apply le_of_mul_le_mul_right _ (hp.trans_le hr)
  linarith only [hb, congrArg (fun a : ℝ => a * M) hs,
    mul_nonneg (sq_nonneg p) (volume_nn x), mul_nonneg hp.le (sq_nonneg M)]

theorem seven_halves_prefix (hn : 1 ≤ (n:ℝ)) (x : VectorProfile n d)
    (T : ℕ) (h : ∀ t, t < T → ¬ fixed 1 x t) :
    (T:ℝ) ≤ 116816 * (n:ℝ)^((7:ℝ)/2) := by
  let M := volume (orbit 1 x T)
  have hM : 0 ≤ M := volume_nn _
  have h₀ := zero_le_one.trans hn
  have he : ((n:ℝ)^((7:ℝ)/2))^2 = (n:ℝ)^7 := by
    rw [← Real.rpow_mul_natCast h₀, show (7:ℝ)/2 * ↑(2:ℕ) = ↑(7:ℕ) by norm_num,
      Real.rpow_natCast]
  have hl : Real.sqrt ((n:ℝ) * M) * M ≤ (n:ℝ)^((7:ℝ)/2) := by
    apply le_of_sq_le_sq _ (Real.rpow_nonneg h₀ _)
    rw [mul_pow,Real.sq_sqrt (mul_nonneg h₀ hM),he]
    have hu : M^3 ≤ ((n:ℝ)^2)^3 := pow_le_pow_left₀ hM (volume_small _) 3
    linarith only [mul_le_mul_of_nonneg_left hu h₀]
  have hn' : (n:ℝ) ≤ (n:ℝ)^((7:ℝ)/2) := by
    apply le_of_sq_le_sq _ (Real.rpow_nonneg h₀ _)
    rw [he]
    exact pow_le_pow_right₀ hn (by decide : 2 ≤ 7)
  dsimp only [M] at hl
  linarith only [hl,hn',tuned_bound hn x T h]

end HK.Euclidean.HD

namespace HK.Euclidean

/-- A uniform quantitative upper bound, including every positive radius. -/
theorem seven_halves :
    ∀ d : ℕ, ∀ n : ℕ, 0 < n → ∀ R : ℝ, 0 < R → ∀ x : VectorProfile n d,
      ∃ T : ℕ, first R x T ∧ (T : ℝ) ≤ 116816 * (n : ℝ)^((7 : ℝ)/2) := by
  intro d n hn R hR x
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨t,ht,hb⟩ := HD.attain_first (HD.rescale R x) _
    (HD.seven_halves_prefix hn₁ (HD.rescale R x))
  exact ⟨t,(HD.scale_first hR x t).mp ht,hb⟩

/-- A final group of m coincident labels contributes m² to the sum M. -/
theorem terminal_bound {n d : ℕ} (hn : 0 < n) {R : ℝ}
    (hR : 0 < R) (x : VectorProfile n d) :
    ∃ T : ℕ, first R x T ∧
      let M := ∑ i, HD.mass (orbit R x T) i
      (T:ℝ) ≤ n + 116815 * Real.sqrt ((n:ℝ) * M) * M := by
  obtain ⟨t,ht,_⟩ := seven_halves d n hn R hR x
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨t,ht,?_⟩
  have hb := HD.tuned_bound hn₁ (HD.rescale R x) t ((HD.scale_first hR x t).mpr ht).2
  rw [HD.terminal_volume hR x t ht] at hb
  exact hb

/-- The approved dimension-free saving, with ε = 1/2. -/
theorem subquartic : Subquartic := by
  refine ⟨1/2,by norm_num,116816,by norm_num,?_⟩
  intro d _ n hn R hR x
  rw [show (4:ℝ)-1/2 = 7/2 by norm_num]
  exact seven_halves d n hn R hR x

/-- Both bounds use the same first-time definition. -/
theorem freezing_bounds : UniformCubicLower ∧ Subquartic :=
  ⟨@cubic_lower, subquartic⟩

#print axioms HK.Euclidean.HD.tuned_bound
#print axioms HK.Euclidean.HD.seven_halves_prefix
#print axioms HK.Euclidean.seven_halves
#print axioms HK.Euclidean.terminal_bound
#print axioms HK.Euclidean.subquartic
#print axioms HK.Euclidean.freezing_bounds

end HK.Euclidean
