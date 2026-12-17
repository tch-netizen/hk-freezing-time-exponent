import Challenge
import HDDouble
import HDWorkCost
import HDSites

/-! In a round without mergers, a moving label sees an exposed neighbour.
Its center contributes at least n/16 to the test. This gives a rate. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


variable {x b : VectorProfile n d} {q : ℝ}

theorem moving_outer (hm : noMerge x) (i : Fin n) (hi : speed x i ≠ 0) :
    1 ≤ ((outer x i).card:ℝ) := by
  have h : (outer x i).Nonempty := by
    by_contra he
    have none (j : Fin n) (hj : j ∈ listeners 1 x i) : ¬ exposed x j :=
      fun e => he ⟨j,mem_outer.mpr ⟨hj,e⟩⟩
    have hb := force_length x i
    rw [Finset.sum_eq_zero fun j hj => by
      rw [equal_of_short hm hj (none _ (self_in x i)) (none _ hj),sub_self,norm_zero]] at hb
    exact hi (le_antisymm (le_of_mul_le_mul_left (by simpa using hb) (deg_pos x i))
      (speed_nn x i))
  exact_mod_cast Finset.card_pos.mpr h

theorem pressure_speed (hn : 1 ≤ (n:ℝ)) (hf : frame x b) (hm : noMerge x) (t : ℝ) :
    (n:ℝ) * t * drift x ≤ pressure x b + 4 * (n:ℝ) * t^2 * loss x := by
  have hn₀ := zero_le_one.trans hn
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left (dissipation x)
    (show 0 ≤ 4 * (n:ℝ) * t^2 by positivity)) (pressure x b))
  unfold drift pressure
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let w := action x (slopes x b (point x b i))
  have hw : 0 ≤ w := (strain_nn x).trans (strain_action hn hf _)
  have h : (n:ℝ) * t * speed x i ≤ w + 4*(n:ℝ) * t^2 * speed x i ^ 2 := by
    by_cases hs : speed x i = 0
    · simpa [hs] using hw
    have h₁ : (n:ℝ) ≤ 16*w := by
      apply le_trans _ (center_action hn hf i)
      exact le_mul_of_one_le_left hn₀ (moving_outer hm i hs)
    linarith only [h₁,mul_nonneg hn₀ (sq_nonneg (8*t*speed x i-1))]
  have h₂ := mul_le_mul_of_nonneg_right (mass_overlap x i) hw
  unfold w at h h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left h (mass_pos x i).le]

theorem pressure_rate (hq : 1 ≤ q) (hn : q^2 = (n:ℝ)) (hf : frame x b)
    (hm : noMerge x) (hx : update 1 x ≠ x) :
    q^5 / 128 ≤ pressure x b / 2 + 34 * (n:ℝ)^4 * loss x := by
  have hp : 0 < q := zero_lt_one.trans_le hq
  have h₁ : 1 ≤ (n:ℝ) := hn ▸ one_le_pow₀ hq
  have hs := pressure_speed h₁ hf hm (q^3)
  have hc := mul_le_mul_of_nonneg_left
    (cost_lower (zero_lt_one.trans_le h₁) hm hx) (pow_nonneg hp.le 5)
  rw [← hn] at hs hc ⊢
  linarith only [hc,hs,mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hq (by decide : 7 ≤ 8)) (loss_nn x)]

def remaining (q : ℝ) (x b : VectorProfile n d) : ℝ :=
  12206 * (n:ℝ)^4 * energy x + q^5/128 * sites x - paired x x b

theorem overlap_progress (hq : 1 ≤ q) (hn : q^2 = (n:ℝ)) (hf : frame x b)
    (hg : frame (update 1 x) b) (hx : update 1 x ≠ x) :
    q^5 / 128 ≤ remaining q x b - remaining q (update 1 x) b := by
  have h₁ : 1 ≤ (n:ℝ) := hn ▸ one_le_pow₀ hq
  have hstep := paired_step h₁ hf hg
  obtain ⟨hle,himp⟩ := count_step x
  unfold remaining
  rcases hle.eq_or_lt with he|hlt
  · rw [he]
    have hr := pressure_rate hq hn hf (himp he) hx
    unfold loss at hstep hr
    linarith only [hstep,hr]
  have hc : (sites (update 1 x):ℝ) + 1 ≤ sites x := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hp : 0 < q := zero_lt_one.trans_le hq
  have he := mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4) (loss_nn x)
  unfold loss at hstep he
  linarith only [hstep,he,pressure_nn h₁ hf,mul_le_mul_of_nonneg_left hc (pow_nonneg hp.le 5)]

#print axioms pressure_speed
#print axioms pressure_rate
#print axioms overlap_progress

end HK.Euclidean.HD
end
