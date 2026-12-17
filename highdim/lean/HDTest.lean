import Challenge
import HDDefect

/-! Estimate against one fixed test point. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


def testValue (x b : VectorProfile n d) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, overlap x i * kernel n (point x b i) z

variable {x b : VectorProfile n d} {z : EuclideanSpace ℝ (Fin d)}

theorem test_motion (hn : 1 ≤ (n:ℝ)) (hf : frame x b) (hz : ‖z‖ ≤ 2*(n:ℝ)) :
    3/4 * action x (slopes x b z) - strain x / 16 - 85*(n:ℝ)^2 * loss x ≤
      ∑ i, overlap x i * (kernel n (point (update 1 x) b i) z - kernel n (point x b i) z) := by
  have h (i : Fin n) :
      overlap x i * ⟪slopes x b z i,v x i⟫ - 2 * (n:ℝ)^2 * speed x i ^ 2 ≤
      overlap x i * (kernel n (point (update 1 x) b i) z - kernel n (point x b i) z) := by
    have h₁ := kernel_move hn (point x b i) (point (update 1 x) b i) z
    rw [point_move] at h₁
    unfold slopes speed
    linarith only [mul_le_mul_of_nonneg_left h₁ (overlap_nn x i),
      mul_le_mul_of_nonneg_right (overlap_le x i)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖v x i‖))]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at ht
  linarith only [ht,overlap_action hn hf hz,
    mul_le_mul_of_nonneg_left (square_speeds x) (sq_nonneg (n:ℝ))]

theorem test_contact (hn : 1 ≤ (n:ℝ)) (hf : frame x b) (hg : frame (update 1 x) b)
    (hz : ‖z‖ ≤ 2*(n:ℝ)) :
    -(strain x/16 + 6001*(n:ℝ)^2 * loss x) ≤
      ∑ i, (overlap (update 1 x) i - overlap x i) * kernel n (point (update 1 x) b i) z := by
  refine transport hn x _ (fun i => kernel_nn (Nat.cast_nonneg _) (hg.1 i) hz) ?_
  intro i j hj
  rw [← point_edge_next hf hj,abs_le]
  constructor
  · have h := kernel_lip (Nat.cast_nonneg _) (hg.1 j) (hg.1 i) hz
    rw [norm_sub_rev (point (update 1 x) b j) (point (update 1 x) b i)] at h
    linarith only [h]
  · exact kernel_lip (Nat.cast_nonneg _) (hg.1 i) (hg.1 j) hz

theorem test_step (hn : 1 ≤ (n:ℝ)) (hf : frame x b) (hg : frame (update 1 x) b)
    (hz : ‖z‖ ≤ 2*(n:ℝ)) :
    action x (slopes x b z) / 2 ≤
      testValue (update 1 x) b z - testValue x b z + 6086*(n:ℝ)^2 * loss x := by
  have h₁ := test_motion hn hf hz
  have h₂ := test_contact hn hf hg hz
  simp only [mul_sub,Finset.sum_sub_distrib] at h₁
  simp only [sub_mul,Finset.sum_sub_distrib] at h₂
  unfold testValue
  linarith only [h₁,h₂,strain_action hn hf z,strain_nn x]

#print axioms test_motion
#print axioms test_contact
#print axioms test_step

end HK.Euclidean.HD
end
