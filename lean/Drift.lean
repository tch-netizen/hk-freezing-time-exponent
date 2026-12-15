import Challenge
import Front

namespace HK

variable {n : ℕ} {R : ℝ} {x : Profile n} {a : Fin n}

/-- The front has a neighbor at another opinion, in addition to all
labels at the same opinion. -/
theorem mass_lt_degree (hR : 0 < R) (ha : Front R x a) :
    mass x a < (neighbors R x a).card := by
  let s := neighbors R x a
  let e := Finset.univ.filter fun j => x j = x a
  have he : e ⊆ s := by
    intro j hj
    have hx : x j = x a := (Finset.mem_filter.mp hj).2
    exact (mem_iff x a j).mpr (by simp [hx, hR.le])
  obtain ⟨j,hj,hne⟩ := ha.1
  apply Finset.card_lt_card
  exact ⟨he, fun hs => hne (Finset.mem_filter.mp (hs hj)).2⟩

private theorem drift_count (hR : 0 < R) (ha : Front R x a)
    (d : ℝ) (h : ∀ j : Fin n, x a < x j → d ≤ x j - x a) :
    ((neighbors R x a).card : ℝ) * d ≤
      ((neighbors R x a).card : ℝ) * (step R x a - x a) + (mass x a : ℝ) * d := by
  let s := neighbors R x a
  let e := Finset.univ.filter fun j => x j = x a
  have he : e ⊆ s := by
    intro j hj
    have hx : x j = x a := (Finset.mem_filter.mp hj).2
    exact (mem_iff x a j).mpr (by simp [hx, hR.le])
  have hes : (s.filter fun j => x j = x a) = e := by
    ext j
    simp only [e, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun hx =>
      ⟨he (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx⟩), hx⟩⟩
  have hsum : (∑ _j ∈ s, d) ≤
      ∑ j ∈ s, ((x j - x a) + if x j = x a then d else 0) := by
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases heq : x j = x a
    · simp [heq]
    · rw [if_neg heq, add_zero]
      exact h j ((front_le ha j hj).lt_of_ne (Ne.symm heq))
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, hes,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hdeg : 0 < (s.card : ℝ) := degree_pos hR x a
  have hmul : (s.card : ℝ) * step R x a = ∑ j ∈ s, x j := by
    rw [step, mul_div_cancel₀ _ hdeg.ne']
  rw [← hmul] at hsum
  rw [mul_sub]
  exact hsum

/-- If at least half the neighborhood differs from the front's opinion,
the front moves by at least half the gap. -/
theorem front_drift_many (hR : 0 < R) (ha : Front R x a)
    (d : ℝ) (hd : 0 ≤ d) (h : ∀ j : Fin n, x a < x j → d ≤ x j - x a)
    (hm : 2 * mass x a ≤ (neighbors R x a).card) :
    d ≤ 2 * (step R x a - x a) := by
  have hm' : 2 * (mass x a : ℝ) ≤ ((neighbors R x a).card : ℝ) := by
    exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (degree_pos hR x a)
  nlinarith only [drift_count hR ha d h, mul_le_mul_of_nonneg_right hm' hd]

/-- A gap on the right of the active front forces drift. Extra neighbors
can increase the denominator, but each new label also contributes the gap. -/
theorem front_drift (hR : 0 < R) (ha : Front R x a)
    (d : ℝ) (hd : 0 ≤ d) (h : ∀ j : Fin n, x a < x j → d ≤ x j - x a) :
    d ≤ ((mass x a : ℝ)+1)*(step R x a - x a) := by
  have hm : (mass x a : ℝ) + 1 ≤ ((neighbors R x a).card : ℝ) := by
    rw [← Nat.cast_succ]
    exact Nat.cast_le.mpr (mass_lt_degree hR ha)
  have hsum := drift_count hR ha d h
  have hdeg := degree_pos hR x a
  have hm0 : 0 ≤ (mass x a : ℝ) := Nat.cast_nonneg _
  apply le_of_mul_le_mul_left _ hdeg
  nlinarith only [mul_le_mul_of_nonneg_left hsum (show 0 ≤ (mass x a : ℝ)+1 by positivity),
    mul_nonneg (mul_nonneg hm0 hd) (sub_nonneg.mpr hm)]

theorem front_increases (hR : 0 < R) (ha : Front R x a) :
    x a ≤ step R x a := by
  have h := front_drift hR ha 0 le_rfl (fun _ hj => (sub_pos.mpr hj).le)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

#print axioms mass_lt_degree
#print axioms front_drift
#print axioms front_drift_many
#print axioms front_increases

end HK
