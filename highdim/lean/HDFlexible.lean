import Challenge
import HDSize

/-! Keep the actual total overlap on each copy of the measure.
The two error terms telescope as a difference of squares. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}

variable {x b : VectorProfile n d} {q : ℝ}

theorem exact_pair_half (hn : 1 ≤ (n:ℝ)) (hf : frame x b) (hg : frame (update 1 x) b)
    {y : VectorProfile n d} (hy : frame y b) :
    (∑ k, overlap y k * action x (slopes x b (point y b k))) / 2 ≤
      paired (update 1 x) y b - paired x y b + 6086*(n:ℝ)^2 * volume y * loss x := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    mul_le_mul_of_nonneg_left (test_step hn hf hg (hy.1 k)) (overlap_nn y k)
  simp only [← mul_div_assoc,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_div,← Finset.sum_mul] at h
  unfold paired volume
  linarith only [h]

theorem exact_pair_step (hn : 1 ≤ (n:ℝ)) (hf : frame x b) (hg : frame (update 1 x) b) :
    pressure x b / 2 ≤ paired (update 1 x) (update 1 x) b - paired x x b +
      6086*(n:ℝ)^2 * (volume (update 1 x) ^ 2 - volume x ^ 2) := by
  have h₁ := exact_pair_half hn hf hg hf
  have h₂ := exact_pair_half hn hf hg hg
  rw [paired_swap x (update 1 x)] at h₂
  have h₃ : 0 ≤ ∑ k, overlap (update 1 x) k *
      action x (slopes x b (point (update 1 x) b k)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (overlap_nn _ _)
      ((strain_nn x).trans (strain_action hn hf _))
  unfold pressure
  rw [volume_step] at h₂ ⊢
  linarith only [h₁,h₂,h₃]

theorem flexible_rate (hn : 1 ≤ (n:ℝ)) (hq : (n:ℝ) ≤ q) (hf : frame x b)
    (hm : noMerge x) (hx : update 1 x ≠ x) :
    (n:ℝ)*q/128 ≤ pressure x b / 2 + 34 * (n:ℝ) * q^2 * loss x := by
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have hq₀ := hp.le.trans hq
  have hs := pressure_speed hn hf hm q
  have hc := mul_le_mul_of_nonneg_left (cost_lower hp hm hx) (mul_nonneg hp.le hq₀)
  linarith only [hs,hc,mul_le_mul_of_nonneg_right hq
    (mul_nonneg (mul_nonneg hp.le hq₀) (loss_nn x))]

def earned (q : ℝ) (x b : VectorProfile n d) : ℝ :=
  paired x x b + 6086*(n:ℝ)^2 * volume x ^ 2 + 34*(n:ℝ)*q^2 * volume x -
    (n:ℝ)*q/128 * sites x

theorem earned_step (hn : 1 ≤ (n:ℝ)) (hq : (n:ℝ) ≤ q) (hf : frame x b)
    (hg : frame (update 1 x) b) (hx : update 1 x ≠ x) :
    (n:ℝ)*q/128 ≤ earned q (update 1 x) b - earned q x b := by
  have hs := exact_pair_step hn hf hg
  rw [volume_step] at hs
  unfold earned
  rw [volume_step]
  obtain ⟨hle,himp⟩ := count_step x
  rcases hle.eq_or_lt with he|hlt
  · rw [he]
    linarith only [hs,flexible_rate hn hq hf (himp he) hx]
  have hc : (sites (update 1 x):ℝ) + 1 ≤ sites x := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hp : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  linarith only [hs,pressure_nn hn hf,mul_le_mul_of_nonneg_left hc
    (mul_nonneg hp (hp.trans hq)), mul_nonneg (mul_nonneg hp (sq_nonneg q)) (loss_nn x)]

#print axioms exact_pair_step
#print axioms flexible_rate
#print axioms earned_step

end HK.Euclidean.HD
end
