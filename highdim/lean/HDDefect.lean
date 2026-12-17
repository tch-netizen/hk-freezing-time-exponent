import Challenge
import HDTilt
import HDTransport

/-! Replacing degree by contact weight costs the old squared edge lengths,
which can be absorbed by the quadratic part of the test. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


def discount (x u : VectorProfile n d) (i j : Fin n) : ℝ :=
  ‖x i-x j‖^2 * ⟪u i,v x i⟫

theorem discount_sum (x u : VectorProfile n d) :
    (∑ i, ∑ j ∈ listeners 1 x i, discount x u i j) =
      action x u - ∑ i, overlap x i * ⟪u i,v x i⟫ := by
  rw [action,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul,overlap_defect,Finset.sum_mul]
  rfl

theorem discount_edge (hn : 1 ≤ (n:ℝ)) (x u : VectorProfile n d) {i j : Fin n}
    (hj : j ∈ listeners 1 x i) (hu : ‖u j‖ ≤ 9*(n:ℝ))
    (hg : ‖u i-u j‖^2 ≤ 4*(n:ℝ)*tension x u i j) :
    discount x u i j + discount x u j i ≤
      (1/8) * ‖x i-x j‖^2 + 162 * (n:ℝ)^2 * ‖v x i + v x j‖^2 +
      (1/4) * tension x u i j + 4 * (n:ℝ) * speed x i ^ 2 := by
  have hp := zero_lt_one.trans_le hn
  have hr := pow_le_pow_left₀ (norm_nonneg _) (mem_row.mp hj) 2
  rw [one_pow] at hr
  have h₁ : ⟪u j,v x i + v x j⟫ ≤ 1/8 + 162 * (n:ℝ)^2 * ‖v x i + v x j‖^2 := by
    have h := (inner_upper (u j) (v x i + v x j)).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
    linarith only [h,sq_nonneg (1-36*(n:ℝ)*‖v x i + v x j‖)]
  have h₂ : ⟪u i-u j,v x i⟫ ≤ (1/4) * tension x u i j + 4*(n:ℝ)*speed x i^2 := by
    apply (inner_upper _ _).trans
    apply le_of_mul_le_mul_left _ hp
    unfold speed
    linarith only [hg,sq_nonneg (‖u i-u j‖ - 8*(n:ℝ)*‖v x i‖)]
  have ht : 0 ≤ tension x u i j := by
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hg) (by positivity)
  rw [inner_add_right] at h₁
  rw [inner_sub_left] at h₂
  rw [discount,discount,norm_sub_rev (x j) (x i)]
  have h₃ : 0 ≤ 162*(n:ℝ)^2 * ‖v x i + v x j‖^2 +
      (1/4) * tension x u i j + 4*(n:ℝ)*speed x i ^ 2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖x i-x j‖),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg ‖x i-x j‖),mul_le_mul_of_nonneg_right hr h₃]

theorem overlap_action {x b : VectorProfile n d} (hn : 1 ≤ (n:ℝ)) (hf : frame x b)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ ≤ 2*(n:ℝ)) :
    3/4 * action x (slopes x b z) - strain x/16 - 83*(n:ℝ)^2 * loss x ≤
      ∑ i, overlap x i * ⟪slopes x b z i,v x i⟫ := by
  let u := slopes x b z
  have hu (j : Fin n) : ‖u j‖ ≤ 9*(n:ℝ) :=
    slope_size (Nat.cast_nonneg _) (hf.1 j) hz
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := listeners 1 x i) fun j hj =>
      discount_edge hn x u hj (hu j) (frame_tension hn hf z hj).2
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← swap x (discount x u),discount_sum,
    action_eq] at h
  have h₁ := mul_le_mul_of_nonneg_left (drop x) (sq_nonneg (n:ℝ))
  have h₂ := mul_le_mul_of_nonneg_left (edge_square x) (Nat.cast_nonneg (α := ℝ) n)
  unfold rowCost at h₁
  unfold strain
  dsimp only [u] at h
  linarith only [h,h₁,h₂]

#print axioms discount_edge
#print axioms overlap_action

end HK.Euclidean.HD
end
