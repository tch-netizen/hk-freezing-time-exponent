import Challenge
import Front

namespace HK

variable {n : ℕ} {R : ℝ} {x : Profile n} {a j : Fin n}

private theorem centered_sum (hR : 0 < R) (x : Profile n) (a : Fin n) (z : ℝ) :
    (∑ i ∈ neighbors R x a, (x i - z)) =
      ((neighbors R x a).card : ℝ) * (step R x a - z) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, step,
    mul_div_cancel₀ _ (degree_pos hR x a).ne']

private theorem front_step_range (hR : 0 < R) (ha : Front R x a) :
    x a ≤ step R x a ∧ step R x a ≤ x a + R := by
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (degree_pos hR x a)
    rw [← centered_sum hR]
    exact Finset.sum_nonneg fun i hi => sub_nonneg.mpr (front_le ha i hi)
  · apply sub_nonpos.mp
    apply le_of_mul_le_mul_left _ (degree_pos hR x a)
    rw [mul_zero, ← centered_sum hR]
    apply Finset.sum_nonpos
    intro i hi
    linarith only [((mem_iff x a i).mp hi).1]

private theorem split_sum (s t : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ i ∈ s \ t, f i) + (∑ i ∈ s ∩ t, f i) = ∑ i ∈ s, f i := by
  have he : s \ t = s \ (s ∩ t) := by
    ext i
    simp
  rw [he, Finset.sum_sdiff (show s ∩ t ⊆ s from Finset.inter_subset_left)]

/-- Removing an initial segment of the old neighbourhood leaves its sum
relative to the old average nonnegative. All new contacts are additional. -/
private theorem fresh_bound (hR : 0 < R) (hj : x a ≤ x j) :
    (∑ i ∈ neighbors R x j \ neighbors R x a, (x i - step R x a)) ≤
      ((neighbors R x j).card : ℝ) * (step R x j - step R x a) := by
  rw [← centered_sum hR, ← split_sum (neighbors R x j) (neighbors R x a)]
  apply le_add_of_nonneg_right
  by_cases h : step R x a ≤ x j - R
  · apply Finset.sum_nonneg
    intro i hi
    linarith only [h, ((mem_iff x j i).mp (Finset.mem_inter.mp hi).1).2]
  · have hlo : (∑ i ∈ neighbors R x a \ neighbors R x j,
        (x i - step R x a)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hi
      have hleft : x i < x j - R := by
        by_contra! hbad
        apply hn
        rw [mem_iff]
        constructor <;> linarith only [hj, ((mem_iff x a i).mp ha).1, hbad]
      linarith only [h, hleft]
    have he := split_sum (neighbors R x a) (neighbors R x j)
      (fun i => x i - step R x a)
    rw [centered_sum hR, sub_self, mul_zero] at he
    rw [Finset.inter_comm]
    linarith only [he, hlo]

private theorem fresh_far (hj : x a ≤ x j) (i : Fin n)
    (hi : i ∈ neighbors R x j \ neighbors R x a) : x a + R < x i := by
  obtain ⟨hji, hai⟩ := Finset.mem_sdiff.mp hi
  by_contra! h
  apply hai
  rw [mem_iff]
  constructor <;> linarith only [h, hj, ((mem_iff x j i).mp hji).2]

theorem front_mono (hR : 0 < R) (ha : Front R x a) (j : Fin n)
    (hj : x a ≤ x j) : step R x a ≤ step R x j := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (degree_pos hR x j)
  refine le_trans ?_ (fresh_bound hR hj)
  exact Finset.sum_nonneg fun i hi =>
    sub_nonneg.mpr ((front_step_range hR ha).2.trans (fresh_far hj i hi).le)

#print axioms front_mono

private theorem front_fresh (hR : 0 < R) (ha : Front R x a) (j : Fin n)
    (hj : step R x a < step R x j) :
    x a ≤ x j ∧ (neighbors R x j \ neighbors R x a).Nonempty := by
  classical
  have hx : x a ≤ x j := by
    by_contra! h
    have hfix := inactive_step hR (show ¬ Active R x j from fun hj' =>
      h.not_le (ha.2 j hj'))
    linarith only [hfix, hj, h, (front_step_range hR ha).1]
  -- Without a new contact the front and j would read the same labels.
  have hex : ∃ i, i ∈ neighbors R x j \ neighbors R x a := by
    by_contra! hn
    have hsub : neighbors R x j ⊆ neighbors R x a := by
      intro i hi
      by_contra h
      exact hn i (Finset.mem_sdiff.mpr ⟨hi, h⟩)
    have hja := ((mem_iff x a j).mp (hsub (self_mem hR x j))).1
    have he : neighbors R x j = neighbors R x a := by
      apply Finset.Subset.antisymm hsub
      intro i hi
      rw [mem_iff]
      constructor <;> linarith only [hja, hx, front_le ha i hi, ((mem_iff x a i).mp hi).1]
    exact hj.ne (by unfold step; rw [he])
  exact ⟨hx, hex⟩

theorem front_gap (hR : 0 < R) (ha : Front R x a)
    (hs : step R x a - x a < R/2) (j : Fin n)
    (hj : step R x a < step R x j) :
    R ≤ 2*(n:ℝ)*(step R x j - step R x a) := by
  obtain ⟨hx, i, hi⟩ := front_fresh hR ha j hj
  have hi' : x i - step R x a ≤
      (∑ b ∈ neighbors R x j \ neighbors R x a, (x b - step R x a)) :=
    Finset.single_le_sum (f := fun b => x b - step R x a)
      (fun b hb => by dsimp; linarith only [fresh_far hx b hb, hs, hR]) hi
  have hc : (neighbors R x j).card ≤ n := by
    simpa using Finset.card_le_univ (neighbors R x j)
  have hmass := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc : ((neighbors R x j).card : ℝ) ≤ n)
    (sub_nonneg.mpr hj.le)
  linarith only [fresh_far hx i hi, hs, hi', fresh_bound hR hx, hmass]

#print axioms front_gap

/-- Measuring separation by the old degree of the front, each additional
contact contributes to both the numerator and the denominator. -/
theorem front_gap_local (hR : 0 < R) (ha : Front R x a)
    (hs : step R x a - x a < R/2) (j : Fin n)
    (hj : step R x a < step R x j) :
    R ≤ 4*((neighbors R x a).card:ℝ)*(step R x j - step R x a) := by
  obtain ⟨hx, hex⟩ := front_fresh hR ha j hj
  let f := neighbors R x j \ neighbors R x a
  have hf : 1 ≤ (f.card : ℝ) := by
    exact_mod_cast (show 1 ≤ f.card from Finset.card_pos.mpr hex)
  have hk : 1 ≤ ((neighbors R x a).card : ℝ) := by
    exact_mod_cast (show 1 ≤ (neighbors R x a).card from
      Finset.card_pos.mpr ⟨a, self_mem hR x a⟩)
  have hsum : (f.card : ℝ) * (R/2) ≤
      ((neighbors R x j).card : ℝ) * (step R x j - step R x a) := by
    refine le_trans ?_ (fresh_bound hR hx)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    linarith only [hs, fresh_far hx i hi]
  have hc : ((neighbors R x j).card : ℝ) ≤ (f.card : ℝ) + (neighbors R x a).card := by
    exact_mod_cast (show (neighbors R x j).card ≤ f.card + (neighbors R x a).card from
      Finset.card_le_card_sdiff_add_card)
  have hmul : ((neighbors R x j).card : ℝ) ≤ 2 * f.card * ((neighbors R x a).card : ℝ) := by
    linarith only [hc, mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg f.card),
      mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (neighbors R x a).card)]
  apply le_of_mul_le_mul_left _ (show 0 < (f.card : ℝ) by linarith only [hf])
  linarith only [hsum, mul_le_mul_of_nonneg_right hmul (sub_nonneg.mpr hj.le)]

#print axioms front_gap_local

/-- A front that advances less than R/n keeps every old neighbour at the
next simultaneous step. New neighbours are allowed. -/
theorem carry (hR : 0 < R) (ha : Front R x a)
    (hs : (n:ℝ)*(step R x a - x a) < R) :
    neighbors R x a ⊆ neighbors R (step R x) a := by
  intro j hj
  have hx := front_le ha j hj
  have hym := front_mono hR ha j hx
  rw [mem_iff]
  refine ⟨?_, (sub_nonpos.mpr hym).trans hR.le⟩
  have hsub : neighbors R x a ⊆ neighbors R x j := by
    intro i hi
    rw [mem_iff]
    constructor <;> linarith only [hx, front_le ha i hi, ((mem_iff x a j).mp hj).1,
      ((mem_iff x a i).mp hi).1]
  let f := neighbors R x j \ neighbors R x a
  have hc : (f.card : ℝ) + (neighbors R x a).card = ((neighbors R x j).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hf : f.card ≤ n := by simpa using Finset.card_le_univ f
  have hya := (front_step_range hR ha).1
  have hmass : x j - x a ≤ ((neighbors R x a).card:ℝ) * (step R x a - x a) := by
    rw [← centered_sum hR]
    exact Finset.single_le_sum (f := fun b => x b - x a)
      (fun b hb => sub_nonneg.mpr (front_le ha b hb)) hj
  have hcost : (f.card : ℝ) * (x j - x a) ≤ ((neighbors R x a).card:ℝ) * R := by
    have hsmall : (f.card : ℝ) * (step R x a - x a) ≤ R :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hf) (sub_nonneg.mpr hya)).trans hs.le
    linarith only [mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg f.card),
      mul_le_mul_of_nonneg_left hsmall (degree_pos hR x a).le]
  have hsum : (∑ b ∈ f, (x b - step R x a)) ≤ (f.card:ℝ) * (x j - x a + R) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro b hb
    linarith only [hya, ((mem_iff x j b).mp (Finset.mem_sdiff.mp hb).1).1]
  have hzero := centered_sum hR x a (step R x a)
  rw [sub_self, mul_zero] at hzero
  have he := Finset.sum_sdiff hsub (f := fun b => x b - step R x a)
  rw [hzero, add_zero, centered_sum hR] at he
  apply le_of_mul_le_mul_left _ (degree_pos hR x j)
  rw [← he, ← hc]
  linarith only [hsum, hcost]

#print axioms carry

end HK
