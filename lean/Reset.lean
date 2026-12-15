import Challenge
import StageTail
import PlanStart

/-! Pressure excess between switches, at a switch and at the initial
profile of the explicit plan. -/

namespace HK.Wire

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {q : ℝ}
    {W W' F G : Fin n → ℝ}

noncomputable def excess (q : ℝ) (W F : Fin n → ℝ) : ℝ :=
  ∑ i, W i * max (F i - q) 0

/-- A nonpositive load can only reduce the excess. -/
theorem excess_row (hp : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, (∑ j, P i j) = 1)
    (hstep : ∀ i, G i ≤ ∑ j, P i j * F j) (i : Fin n) :
    max (G i - q) 0 ≤ ∑ j, P i j * max (F j - q) 0 := by
  apply max_le
  · calc
      _ ≤ (∑ j, P i j * F j) - q := sub_le_sub_right (hstep i) _
      _ = ∑ j, P i j * (F j - q) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hp i j)
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hp i j) (le_max_right _ _)

/-- Each fixed graph update preserves the upper bound on weighted excess. -/
theorem excess_nonincreasing (hp : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, (∑ j, P i j) = 1)
    (hw : ∀ i, 0 < W i) (hinv : ∀ j, (∑ i, W i * P i j) = W j)
    (hstep : ∀ i, G i ≤ ∑ j, P i j * F j) : excess q W G ≤ excess q W F := by
  unfold excess
  calc
    _ ≤ ∑ i, W i * ∑ j, P i j * max (F j - q) 0 :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (excess_row hp hrow hstep i) (hw i).le
    _ = _ := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hinv]

/-- Two affected pressures may each increase by at most one. Their new
weights pay for the increase. All old contributions retain at most their
old weights. -/
theorem excess_switch (f g : Fin n)
    (hw : ∀ i, 0 < W' i) (hwle : ∀ i, W' i ≤ W i)
    (hf : G f ≤ F f + 1) (hg : G g ≤ F g + 1)
    (hrest : ∀ i, i ≠ f → i ≠ g → G i ≤ F i) :
    excess q W' G ≤ excess q W F + W' f + W' g := by
  have hpoint (i : Fin n) :
      max (G i - q) 0 ≤ max (F i - q) 0 +
        (if i = f then 1 else 0) + (if i = g then 1 else 0) := by
    apply max_le
    · by_cases hif : i = f
      · subst i
        rw [if_pos rfl]
        split <;> linarith only [hf, le_max_left (F f - q) 0]
      rw [if_neg hif]
      by_cases hig : i = g
      · subst i
        rw [if_pos rfl]
        linarith only [hg, le_max_left (F g - q) 0]
      rw [if_neg hig]
      linarith only [hrest i hif hig, le_max_left (F i - q) 0]
    · split_ifs <;> linarith only [le_max_right (F i - q) 0]
  unfold excess
  calc
    _ ≤ ∑ i, (W i * max (F i - q) 0 + (if i = f then W' i else 0) +
        (if i = g then W' i else 0)) := by
      refine Finset.sum_le_sum fun i _ =>
        (mul_le_mul_of_nonneg_left (hpoint i) (hw i).le).trans ?_
      simp only [mul_add, mul_ite, mul_one, mul_zero]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (hwle i) (le_max_right _ _)) le_rfl) le_rfl
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

theorem reset_switch (hq : 0 < q) (f g : Fin n)
    (hw : ∀ i, 0 < W' i) (hwle : ∀ i, W' i ≤ W i)
    (hwf : W' f ≤ 1/(2*q+2)) (hwg : W' g ≤ 1/(2*q+2))
    (hf : G f ≤ F f + 1) (hg : G g ≤ F g + 1)
    (hrest : ∀ i, i ≠ f → i ≠ g → G i ≤ F i)
    (he : excess q W F ≤ 1/(50*q)) :
    excess q W' G ≤ 2/q := by
  have hm : 1/(2*q+2) ≤ 1/(2*q) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  refine (excess_switch f g hw hwle hf hg hrest).trans ?_
  calc
    _ ≤ 1/(50*q) + 1/(2*q) + 1/(2*q) :=
      add_le_add (add_le_add he (hwf.trans hm)) (hwg.trans hm)
    _ ≤ _ := by
      have hl : 1 / (50*q) ≤ 1/q :=
        one_div_le_one_div_of_le hq (by linarith)
      calc
        _ ≤ 1/q + 1/(2*q) + 1/(2*q) := add_le_add (add_le_add hl le_rfl) le_rfl
        _ = _ := by ring

#print axioms excess_row
#print axioms excess_nonincreasing
#print axioms excess_switch
#print axioms reset_switch

end HK.Wire

namespace HK.Wire.Plan

variable {k n : ℕ}

private theorem initial_room (hk : 0 < k) (hn : n ≤ 2*middle k) :
    50*(n:ℝ) ≤ (crowd k:ℝ)^2 := by
  have hp : 0 < padScale := Nat.pow_pos (by decide : 0 < q)
  have hm : 2 ≤ q := by decide
  have hpad : k ≤ pads k := Nat.le_mul_of_pos_left k hp
  have hcrowd : crowd k = 1000*q*pads k := by
    unfold crowd crowdScale pads
    rw [mul_assoc]
  have hbig : 50*n ≤ crowd k := by
    unfold middle at hn
    rw [hcrowd, Nat.mul_assoc]
    have hlow := Nat.mul_le_mul_right (pads k) hm
    omega
  have hpos : 0 < crowd k := Nat.lt_of_lt_of_le (by decide : 0 < q) (crowd_ge_q hk)
  have hsq := le_self_pow₀ (show (1:ℕ) ≤ crowd k from hpos) (by decide : (2:ℕ) ≠ 0)
  exact_mod_cast hbig.trans hsq

/-- Initial pressure cap in the actual weighted chain, including mirrored
edges. -/
theorem initial_stress_cap (hk : 0 < k) (i : Fin (2*middle k)) :
    stress (weights k) 1 (initial k) i ≤ (q:ℝ) + 1/(crowd k:ℝ)^2 := by
  rw [initial_stress hk]
  split
  · exact (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · exact le_rfl

/-- The estimate applies to the entire pressure vector and to any
restriction to at most the same number of entries, including one half. -/
theorem initial_excess (hk : 0 < k) (hn : n ≤ 2*middle k)
    (e : Fin n → Fin (2*middle k)) (W : Fin n → ℝ)
    (hw : ∀ i, W i ≤ 1/(q:ℝ)) :
    excess (q:ℝ) W (fun i => stress (weights k) 1 (initial k) (e i)) ≤
      1/(50*(q:ℝ)) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by decide : 0 < q)
  have hm : 0 < (crowd k : ℝ) := hq.trans_le (Nat.cast_le.mpr (crowd_ge_q hk))
  unfold excess
  calc
    _ ≤ ∑ _i : Fin n, (1/(q:ℝ)) * (1/(crowd k:ℝ)^2) := by
      apply Finset.sum_le_sum
      intro i _
      refine mul_le_mul (hw i) ?_ (le_max_right _ _) (by positivity)
      apply max_le
      · linarith only [initial_stress_cap hk (e i)]
      · positivity
    _ = (n:ℝ) / ((q:ℝ) * (crowd k:ℝ)^2) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (initial_room hk hn) hq.le]

#print axioms initial_stress_cap
#print axioms initial_excess

end HK.Wire.Plan
