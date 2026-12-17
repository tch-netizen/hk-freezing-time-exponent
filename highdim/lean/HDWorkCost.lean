import Challenge
import HDSigned

/-!
Global control of unequal contacts even in dense configurations.
Use K = 64 n twice, first summing over centers and then at a moving label.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


variable {x : VectorProfile n d}

theorem links_bound (hn : 0 < (n : ℝ)) (hm : noMerge x) :
    links x ≤ 128 * (n:ℝ) * drift x + 4160 * (n:ℝ)^2 * loss x := by
  have hK : 0 < 64 * (n:ℝ) := by positivity
  have h (k : Fin n) : 64 * (n:ℝ) * work x 2 k ≤
      2 * (64 * (n:ℝ)) * drift x + links x +
      ((64*(n:ℝ))^2 + 64 * (n:ℝ) * n) * loss x := by
    refine (signed_work hK x k).trans ?_
    exact add_le_add_right (add_le_add_right (mul_le_mul_of_nonneg_left (light_le x k)
      (by positivity)) _) _
  have ht := Finset.sum_le_sum (s := Finset.univ) fun k _ => h k
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at ht
  apply le_of_mul_le_mul_left _ hn
  linarith only [ht, mul_le_mul_of_nonneg_left (links_work hm) hn.le]

theorem cost_lower (hn : 0 < (n : ℝ)) (hm : noMerge x) (hx : update 1 x ≠ x) :
    1 ≤ 64 * drift x + 4096 * (n:ℝ) * loss x := by
  obtain ⟨i,hi⟩ : ∃ i, speed x i ≠ 0 := by
    by_contra he
    apply hx
    funext i
    have hz : speed x i = 0 := by by_contra h; exact he ⟨i,h⟩
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  have hk : 0 < 64 * (n:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_left (moving_work hm i hi) hn.le, signed_work hk x i,
    links_bound hn hm, mul_le_mul_of_nonneg_left (light_le x i) hn.le,
    mul_nonneg (sq_nonneg (n:ℝ)) (loss_nn x)]

def totalWork (x : VectorProfile n d) : ℝ := ∑ k, mass x k * work x 2 k
def totalLight (x : VectorProfile n d) : ℝ := ∑ k, mass x k * lightWork x k

theorem total_comparison {K : ℝ} (hK : 0 < K) (x : VectorProfile n d) :
    K * totalWork x ≤ 2 * K * totalLight x + (n:ℝ)^2 *
      (links x + (K^2 + K*n) * loss x) := by
  let b := links x + (K^2 + K*(n:ℝ)) * loss x
  have hb : 0 ≤ b := add_nonneg (links_nn x)
    (mul_nonneg (add_nonneg (sq_nonneg K) (mul_nonneg hK.le (Nat.cast_nonneg n))) (loss_nn x))
  have h (k : Fin n) : K * (mass x k * work x 2 k) ≤
      2 * K * (mass x k * lightWork x k) + mass x k * b := by
    unfold b
    linarith only [mul_le_mul_of_nonneg_left (signed_work hK x k) (mass_pos x k).le]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ => h k
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul] at hs
  exact hs.trans (add_le_add_left (mul_le_mul_of_nonneg_right (mass_total x) hb) _)

theorem weighted_motion (hm : noMerge x) (t : ℝ) :
    t * drift x ≤ totalWork x + 4 * t^2 * loss x := by
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left (dissipation x)
    (show 0 ≤ 4 * t^2 by positivity)) (totalWork x))
  unfold drift totalWork
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : t * speed x i ≤ work x 2 i + 4 * t^2 * speed x i ^ 2 := by
    by_cases hi : speed x i = 0
    · simpa [hi] using work_nn x i
    nlinarith only [moving_work hm i hi, sq_nonneg (8*t*speed x i-1)]
  linarith only [mul_le_mul_of_nonneg_left h (mass_pos x i).le]

#print axioms links_bound
#print axioms cost_lower
#print axioms total_comparison
#print axioms weighted_motion

end HK.Euclidean.HD
end
