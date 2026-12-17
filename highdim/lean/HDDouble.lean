import Challenge
import HDTest

/-! First move one copy of the overlap measure, then the other one.
This avoids estimating the variation of products of weights. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


def paired (x y b : VectorProfile n d) : ℝ :=
  ∑ k, overlap y k * testValue x b (point y b k)

def pressure (x b : VectorProfile n d) : ℝ :=
  ∑ k, overlap x k * action x (slopes x b (point x b k))

theorem paired_swap (x y b : VectorProfile n d) : paired x y b = paired y x b := by
  simp only [paired,testValue,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [kernel_comm]
  ring

theorem paired_le (x b : VectorProfile n d) : paired x x b ≤ 32*(n:ℝ)^6 := by
  have h := overlap_total x
  have htest (k : Fin n) : testValue x b (point x b k) ≤ 32*(n:ℝ)^4 := by
    calc
      _ ≤ ∑ i, overlap x i * (32*(n:ℝ)^2) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (kernel_le (Nat.cast_nonneg _) _ _) (overlap_nn x i)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (n:ℝ))]
  calc
    _ ≤ ∑ k, overlap x k * (32*(n:ℝ)^4) := Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (htest k) (overlap_nn x k)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4)]

variable {x y b : VectorProfile n d}

theorem paired_nn (hf : frame x b) : 0 ≤ paired x x b :=
  Finset.sum_nonneg fun k _ => mul_nonneg (overlap_nn x k)
    (Finset.sum_nonneg fun i _ => mul_nonneg (overlap_nn x i)
      (kernel_nn (Nat.cast_nonneg _) (hf.1 i) (hf.1 k)))

theorem paired_half (hn : 1 ≤ (n:ℝ)) (hf : frame x b) (hg : frame (update 1 x) b)
    (hy : frame y b) :
    (∑ k, overlap y k * action x (slopes x b (point y b k))) / 2 ≤
      paired (update 1 x) y b - paired x y b + 6086*(n:ℝ)^4 * loss x := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    mul_le_mul_of_nonneg_left (test_step hn hf hg (hy.1 k)) (overlap_nn y k)
  simp only [← mul_div_assoc,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_div,← Finset.sum_mul] at h
  have ht := mul_le_mul_of_nonneg_right (overlap_total y)
    (mul_nonneg (sq_nonneg (n:ℝ)) (loss_nn x))
  unfold paired
  linarith only [h,ht]

theorem pressure_nn (hn : 1 ≤ (n:ℝ)) (hf : frame x b) : 0 ≤ pressure x b :=
  Finset.sum_nonneg fun k _ => mul_nonneg (overlap_nn x k)
    ((strain_nn x).trans (strain_action hn hf _))

theorem paired_step (hn : 1 ≤ (n:ℝ)) (hf : frame x b) (hg : frame (update 1 x) b) :
    pressure x b / 2 ≤
      paired (update 1 x) (update 1 x) b - paired x x b + 12172*(n:ℝ)^4 * loss x := by
  have h₁ := paired_half hn hf hg hf
  have h₂ := paired_half hn hf hg hg
  rw [paired_swap x (update 1 x)] at h₂
  have h₃ : 0 ≤ ∑ k, overlap (update 1 x) k *
      action x (slopes x b (point (update 1 x) b k)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (overlap_nn _ _)
      ((strain_nn x).trans (strain_action hn hf _))
  unfold pressure
  linarith only [h₁,h₂,h₃]

#print axioms paired_le
#print axioms paired_nn
#print axioms paired_step

end HK.Euclidean.HD
end
