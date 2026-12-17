import Challenge
import HDClip
import HDFrame

/-! A nonnegative two-point test on the translated ball. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


def kernel (N : ℝ) (a b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  32 * N^2 - N * huber (a-b) - ‖a-b‖^2

def slope (N : ℝ) (a b : EuclideanSpace ℝ (Fin d)) :=
  N • radial 2 (a-b) + (2:ℝ) • (a-b)

variable {N : ℝ} {a b c : EuclideanSpace ℝ (Fin d)}

theorem huber_zero : huber (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [huber,radial]

theorem huber_nn (a : EuclideanSpace ℝ (Fin d)) : 0 ≤ huber a := by
  have h := huber_lower a 0
  simp only [huber_zero,show radial 2 (0 : EuclideanSpace ℝ (Fin d)) = 0 by simp [radial],
    sub_zero,inner_zero_left,zero_add] at h
  exact (sq_nonneg _).trans h

theorem kernel_comm (N : ℝ) (a b : EuclideanSpace ℝ (Fin d)) :
    kernel N a b = kernel N b a := by
  rw [kernel,kernel,← neg_sub a b,huber,huber,radial_neg,inner_neg_left,inner_neg_right,
    neg_neg,norm_neg,norm_neg]

theorem kernel_le (hN : 0 ≤ N) (a b : EuclideanSpace ℝ (Fin d)) :
    kernel N a b ≤ 32 * N^2 := by
  unfold kernel
  linarith only [mul_nonneg hN (huber_nn (a-b)),sq_nonneg ‖a-b‖]

theorem kernel_nn (hN : 0 ≤ N) (ha : ‖a‖ ≤ 2*N) (hb : ‖b‖ ≤ 2*N) :
    0 ≤ kernel N a b := by
  have h : ‖a-b‖ ≤ 4*N := by linarith only [norm_sub_le a b,ha,hb]
  have he := huber_lip (a-b) 0
  rw [huber_zero,sub_zero,sub_zero] at he
  unfold kernel
  linarith only [mul_le_mul_of_nonneg_left (he.trans h) hN,
    pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg N]

theorem slope_size (hN : 0 ≤ N) (ha : ‖a‖ ≤ 2*N) (hb : ‖b‖ ≤ 2*N) :
    ‖slope N a b‖ ≤ 9*N := by
  unfold slope
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hN,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left (radial_le 2 (a-b)) hN,norm_sub_le a b,ha,hb]

theorem kernel_lip (hN : 0 ≤ N) (ha : ‖a‖ ≤ 2*N) (hb : ‖b‖ ≤ 2*N) (hc : ‖c‖ ≤ 2*N) :
    kernel N a c - kernel N b c ≤ 9*N*‖a-b‖ := by
  have h := huber_lip (b-c) (a-c)
  rw [sub_sub_sub_cancel_right,norm_sub_rev] at h
  have h₁ : ‖b-c‖ - ‖a-c‖ ≤ ‖a-b‖ := by
    have ht := norm_sub_norm_le (b-c) (a-c)
    rwa [sub_sub_sub_cancel_right,norm_sub_rev b a] at ht
  have h₂ : ‖b-c‖ + ‖a-c‖ ≤ 8*N := by
    linarith only [ha,hb,hc,norm_sub_le a c,norm_sub_le b c]
  unfold kernel
  linarith only [mul_le_mul_of_nonneg_left h hN,
    mul_le_mul h₁ h₂ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)]

theorem kernel_move (hN : 1 ≤ N) (a b c : EuclideanSpace ℝ (Fin d)) :
    ⟪slope N a c,a-b⟫ - 2*N*‖a-b‖^2 ≤ kernel N b c - kernel N a c := by
  have h := huber_drop (a-c) (b-c)
  rw [sub_sub_sub_cancel_right] at h
  have h₁ := norm_sub_sq_real (a-c) (a-b)
  rw [show a-c-(a-b) = b-c by abel] at h₁
  rw [slope,inner_add_left,real_inner_smul_left,real_inner_smul_left,kernel,kernel]
  linarith only [h₁,mul_le_mul_of_nonneg_left h (zero_le_one.trans hN),
    mul_le_mul_of_nonneg_right hN (sq_nonneg ‖a-b‖),sq_nonneg ‖a-b‖]

#print axioms kernel_nn
#print axioms slope_size
#print axioms kernel_lip
#print axioms kernel_move

end HK.Euclidean.HD
end
