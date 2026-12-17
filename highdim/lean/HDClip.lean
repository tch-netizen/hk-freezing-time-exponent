import Challenge
import HDRadial

/-! The radial field at scale two comes from the convex, continuously
differentiable function equal to r²/4 up to r = 2 and r - 1 above it.
The three inequalities below require no differentiation. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


def huber (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪radial 2 x, x⟫ - ‖radial 2 x‖ ^ 2

theorem projection (x u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ ≤ 1) :
    ⟪u - radial 2 x, x - (2:ℝ) • radial 2 x⟫ ≤ 0 := by
  let L : ℝ := max 2 ‖x‖
  have hl : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have he : x - (2:ℝ) • radial 2 x = (L - 2) • radial 2 x := by
    have h : L • radial 2 x = x := by
      change L • L⁻¹ • x = x
      rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
    rw [sub_smul, h]
  rw [he, real_inner_smul_right]
  rcases le_total ‖x‖ 2 with h|h
  · simp [L, max_eq_left h]
  have hn : ‖radial 2 x‖ = 1 := by
    rw [radial_norm, max_eq_right h, div_self (by linarith)]
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_max_left _ _))
  rw [inner_sub_left, real_inner_self_eq_norm_sq, hn]
  have hb := inner_upper u (radial 2 x)
  rw [hn] at hb
  linarith only [hb,hu]

theorem huber_lower (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪radial 2 y, x-y⟫ + ‖radial 2 x - radial 2 y‖^2 ≤ huber x - huber y := by
  have h := projection x (radial 2 y) (radial_le 2 y)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (radial 2 x) (radial 2 y)] at h
  rw [huber, huber, inner_sub_right, norm_sub_sq_real]
  linarith only [h]

theorem clip_cocoercive (x y : EuclideanSpace ℝ (Fin d)) :
    2 * ‖radial 2 x - radial 2 y‖^2 ≤ ⟪radial 2 x - radial 2 y, x-y⟫ := by
  have h := huber_lower y x
  rw [norm_sub_rev, ← neg_sub x y, inner_neg_right] at h
  rw [inner_sub_left]
  linarith only [h,huber_lower x y]

theorem huber_drop (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪radial 2 x, x-y⟫ - ‖x-y‖^2/4 ≤ huber x - huber y := by
  have h := inner_upper (radial 2 x - radial 2 y) (x-y)
  rw [inner_sub_left] at h
  nlinarith only [h,huber_lower x y,sq_nonneg (2 * ‖radial 2 x - radial 2 y‖ - ‖x-y‖)]

theorem huber_lip (x y : EuclideanSpace ℝ (Fin d)) :
    huber x - huber y ≤ ‖x-y‖ := by
  have h := huber_lower y x
  rw [← neg_sub x y, inner_neg_right] at h
  have he := (inner_upper (radial 2 x) (x-y)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (radial_le _ _))
  linarith only [h,he,sq_nonneg ‖radial 2 y - radial 2 x‖]

#print axioms clip_cocoercive
#print axioms huber_drop
#print axioms huber_lip

end HK.Euclidean.HD
end
