import Challenge
import HDTest

/-! Testing at the mean gives at least the mean of the tests.
We use a supporting plane, so the averaging identity cancels its slope. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


theorem supporting_plane {N : ℝ} (hn : 0 ≤ N)
    (a p z : EuclideanSpace ℝ (Fin d)) :
    ⟪slope N p z,a-p⟫ ≤ kernel N z p - kernel N z a := by
  have h₁ := huber_lower (a-z) (p-z)
  rw [sub_sub_sub_cancel_right] at h₁
  have h₂ := norm_add_sq_real (p-z) (a-p)
  rw [show p-z+(a-p) = a-z by abel] at h₂
  rw [kernel_comm N z p,kernel_comm N z a,kernel,kernel,slope,
    inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left h₁ hn,h₂,sq_nonneg ‖a-p‖,
    mul_nonneg hn (sq_nonneg ‖radial 2 (a-z)-radial 2 (p-z)‖)]

variable {x b : VectorProfile n d}

theorem centered_row (hf : frame x b) (i : Fin n) :
    (∑ j ∈ listeners 1 x i, (point x b j - point (update 1 x) b i)) = 0 := by
  have h (j) (hj : j ∈ listeners 1 x i) :
      point x b j - point (update 1 x) b i = x j - update 1 x i := by
    rw [point,point,hf.2 i j hj,sub_sub_sub_cancel_right]
  rw [Finset.sum_congr rfl h,Finset.sum_sub_distrib,Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ]
  change (∑ j ∈ listeners 1 x i, x j) - deg x i • update 1 x i = 0
  rw [row_update,sub_self]

theorem kernel_mean (hf : frame x b) (i : Fin n) (z : EuclideanSpace ℝ (Fin d)) :
    (∑ j ∈ listeners 1 x i, kernel n z (point x b j)) ≤
      deg x i * kernel n z (point (update 1 x) b i) := by
  have hs := Finset.sum_le_sum (s := listeners 1 x i) fun j _ =>
    supporting_plane (Nat.cast_nonneg n) (point x b j) (point (update 1 x) b i) z
  rw [← inner_sum,centered_row hf,inner_zero_right,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul] at hs
  exact sub_nonneg.mp hs

theorem test_mean (hf : frame x b) (y : VectorProfile n d) (i : Fin n) :
    (∑ j ∈ listeners 1 x i, testValue y b (point x b j)) ≤
      deg x i * testValue y b (point (update 1 x) b i) := by
  unfold testValue
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (kernel_mean hf i (point y b k)) (overlap_nn y k)

theorem test_neighbor (hf : frame x b) (y : VectorProfile n d) (i : Fin n) :
    ∃ j ∈ listeners 1 x i, testValue y b (point x b j) ≤
      testValue y b (point (update 1 x) b i) := by
  by_contra h
  apply not_lt_of_ge (test_mean hf y i)
  have hh : (∑ _j ∈ listeners 1 x i, testValue y b (point (update 1 x) b i)) =
      deg x i * testValue y b (point (update 1 x) b i) := by
    rw [Finset.sum_const,nsmul_eq_mul]
    rfl
  rw [← hh]
  exact Finset.sum_lt_sum_of_nonempty ⟨i,self_in x i⟩ fun j hj =>
    lt_of_not_ge fun he => h ⟨j,hj,he⟩

theorem test_edge (hf : frame x b) {i j : Fin n} (h : j ∈ listeners 1 x i) :
    testValue x b (point x b j) - testValue x b (point x b i) ≤ 9*(n:ℝ)^3 := by
  have he := mem_row.mp (mem_symm.mp h)
  rw [← point_edge hf (mem_symm.mp h)] at he
  have hh (k : Fin n) :
      kernel n (point x b k) (point x b j) - kernel n (point x b k) (point x b i) ≤
        9 * (n:ℝ) := by
    rw [kernel_comm _ (point x b k) (point x b j),kernel_comm _ (point x b k) (point x b i)]
    exact (kernel_lip (Nat.cast_nonneg _) (hf.1 j) (hf.1 i) (hf.1 k)).trans
      (mul_le_of_le_one_right (by positivity) he)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    mul_le_mul_of_nonneg_left (hh k) (overlap_nn x k)
  rw [← Finset.sum_mul] at hs
  simp only [mul_sub,Finset.sum_sub_distrib] at hs
  unfold testValue
  linarith only [hs,mul_le_mul_of_nonneg_right (overlap_total x) (Nat.cast_nonneg (α := ℝ) n)]

#print axioms supporting_plane
#print axioms test_mean
#print axioms test_neighbor
#print axioms test_edge

end HK.Euclidean.HD
end
