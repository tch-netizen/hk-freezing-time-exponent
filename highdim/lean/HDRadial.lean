import Challenge
import HDBase

/-! Radial test fields for the symmetric force equation. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}

def radial (r : ℝ) (z : EuclideanSpace ℝ (Fin d)) :=
  (max r ‖z‖)⁻¹ • z

theorem radial_norm (r : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖radial r z‖ = ‖z‖ / max r ‖z‖ := by
  have h : 0 ≤ max r ‖z‖ := le_max_of_le_right (norm_nonneg _)
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h),
    div_eq_inv_mul]

theorem radial_le (r : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖radial r z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [h, radial]
  rw [radial_norm, div_le_iff₀ (lt_max_of_lt_right (norm_pos_iff.mpr h)), one_mul]
  exact le_max_right _ _

theorem radial_self (r : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪radial r z, z⟫ = ‖radial r z‖ * ‖z‖ := by
  rw [radial_norm, radial, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_eq_inv_mul, sq, mul_assoc]

theorem unit_self (z : EuclideanSpace ℝ (Fin d)) :
    ⟪radial 0 z, z⟫ = ‖z‖ := by
  by_cases h : z = 0
  · simp [h]
  rw [radial_self, radial_norm, max_eq_right (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h), one_mul]

theorem radial_neg (r : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    radial r (-z) = -radial r z := by simp [radial]

private theorem mag_mono (r : ℝ) {x y : EuclideanSpace ℝ (Fin d)} (h : ‖x‖ ≤ ‖y‖) :
    ‖radial r x‖ ≤ ‖radial r y‖ := by
  by_cases hx : x = 0
  · simpa only [hx, radial, smul_zero, norm_zero] using norm_nonneg (radial r y)
  have h₀ := norm_pos_iff.mpr hx
  rw [radial_norm, radial_norm, div_le_div_iff₀ (lt_max_of_lt_right h₀)
    (lt_max_of_lt_right (h₀.trans_le h))]
  rcases le_total r ‖y‖ with hr|hr
  · rw [max_eq_right hr, mul_comm ‖x‖]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
  · rw [max_eq_left hr, max_eq_left (h.trans hr)]
    exact mul_le_mul_of_nonneg_right h ((norm_nonneg y).trans hr)

theorem inner_upper (p q : EuclideanSpace ℝ (Fin d)) : ⟪p, q⟫ ≤ ‖p‖ * ‖q‖ :=
  (le_abs_self _).trans (abs_real_inner_le_norm p q)

theorem radial_mono (r : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪radial r x - radial r y, x - y⟫ := by
  have h : 0 ≤ (‖radial r x‖ - ‖radial r y‖) * (‖x‖ - ‖y‖) := by
    rcases le_total ‖x‖ ‖y‖ with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mag_mono r h)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (mag_mono r h)) (sub_nonneg.mpr h)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, radial_self, radial_self]
  linarith only [h, inner_upper (radial r x) y, inner_upper (radial r y) x]

def field (x : VectorProfile n d) (r : ℝ) (k i : Fin n) := radial r (x i - x k)

def work (x : VectorProfile n d) (r : ℝ) (k : Fin n) : ℝ :=
  ∑ i, deg x i * ⟪field x r k i, v x i⟫

def contribution (x : VectorProfile n d) (r : ℝ) (k i j : Fin n) : ℝ :=
  ⟪field x r k i - field x r k j, x i - x j⟫

theorem contrib_nn (x : VectorProfile n d) (r : ℝ) (k i j : Fin n) :
    0 ≤ contribution x r k i j := by
  have h := radial_mono r (x i - x k) (x j - x k)
  rw [sub_sub_sub_cancel_right] at h
  exact h

theorem work_le (x : VectorProfile n d) (r : ℝ) (k : Fin n) : work x r k ≤ force x := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (deg_pos x i).le
  apply le_trans (inner_upper _ _)
  exact mul_le_of_le_one_left (norm_nonneg _) (radial_le _ _)

theorem flux (x : VectorProfile n d) (r : ℝ) (k : Fin n) :
    (∑ i, ∑ j ∈ listeners 1 x i, contribution x r k i j) = 2 * work x r k := by
  let f := fun i j => ⟪field x r k i, x i - x j⟫
  have h (i j : Fin n) : contribution x r k i j = f i j + f j i := by
    change ⟪_ - _, _⟫ = ⟪_, _⟫ + ⟪_, x j - x i⟫
    rw [inner_sub_left, ← neg_sub (x i) (x j), inner_neg_right, sub_eq_add_neg]
  have hsum : (∑ i, ∑ j ∈ listeners 1 x i, f i j) = work x r k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f]
    rw [← inner_sum, row_force, real_inner_smul_right]
  simp only [h, Finset.sum_add_distrib, ← swap x f, hsum, two_mul]

#print axioms radial_mono
#print axioms flux
#print axioms work_le

end HK.Euclidean.HD
end
