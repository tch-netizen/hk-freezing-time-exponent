import Challenge
import Plan
import Tent

/-! Explicit scale separation for the comparison window between activations.
The powers of q are kept symbolic in the inequalities. -/

namespace HK.Wire.Plan

private theorem survival_scale {Q k s : ℝ} (hQ : 512 ≤ Q) (hk : 0 < k)
    (hs : s ≤ Q^170 * k^2) :
    2 * s * ((16 * Q^2)^2 / (Q^100 * k)^2) ≤ 1 := by
  have hq : 0 < Q := by linarith only [hQ]
  have h26 : 512 ≤ Q^26 := hQ.trans
    (le_self_pow₀ (by linarith only [hQ]) (by decide : (26:ℕ) ≠ 0))
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (Q^100 * k)^2), one_mul]
  calc
    _ ≤ 2 * (Q^170 * k^2) * (16 * Q^2)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
        (sq_nonneg _)
    _ = 512 * (Q^174 * k^2) := by ring
    _ ≤ Q^26 * (Q^174 * k^2) := mul_le_mul_of_nonneg_right h26 (by positivity)
    _ = _ := by ring

private theorem signal_scale {Q k n : ℝ} (hQ : 512 ≤ Q) (hk : 0 < k)
    (hn : 0 < n) (hsize : n ≤ 3 * (Q^100 * k)) :
    (Q^2/2) / (1000*Q*Q^120*k) <
      Q * (1/(8*Q)^4) * (1/2) / (4*n*(2*Q)) := by
  have hq : 0 < Q := by linarith only [hQ]
  have h15 : 98304 < 1000 * Q^15 := by
    have hl : Q ≤ Q^15 :=
      le_self_pow₀ (by linarith only [hQ]) (by decide : (15:ℕ) ≠ 0)
    linarith only [hl, hQ]
  rw [div_lt_div_iff₀ (by positivity : 0 < 1000*Q*Q^120*k)
    (by positivity : 0 < 4*n*(2*Q))]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(8*Q)^4 by positivity)
  calc
    _ = 32768 * Q^7 * n := by ring
    _ ≤ 32768 * Q^7 * (3 * (Q^100 * k)) :=
      mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = 98304 * (Q^107*k) := by ring
    _ < 1000 * Q^15 * (Q^107*k) := mul_lt_mul_of_pos_right h15 (by positivity)
    _ = 2 * (8*Q)^4 * (Q * (1/(8*Q)^4) * (1/2) * (1000*Q*Q^120*k)) := by
      field_simp
      ring

/-- A source at g keeps the target i strictly above the pressure threshold,
provided u measures pressure relative to the lower floor. The comparison
only has to hold up to the time being tested. -/
theorem stage_pulse {k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ 3 * (q^100 * k))
    {A K : Matrix (Fin n) (Fin n) ℝ}
    (hp : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, (∑ j, A i j) ≤ 1)
    (b : Fin n → ℝ) (hb : ∀ j, b j ≤ 1)
    (htent : ∀ j, b j - (16 * (q:ℝ)^2)^2 / ((↑(q^100 * k) : ℝ)^2) ≤
      ∑ l, A j l * b l)
    (h : A * K = K * A.transpose)
    (hquad : ∀ x : Fin n → ℝ, (q:ℝ) * (∑ j, x j ^ 2) ≤
      ∑ j, ∑ l, x j * K j l * x l)
    (i g : Fin n) (hi : b i = 1)
    (hdiag : K i i = 2 * (q:ℝ)) (hcol : ∀ j, j ≠ i → K j i = 0)
    (h3 : 1/(8*(q:ℝ))^4 ≤ (A^3) i g)
    (h4 : 1/(8*(q:ℝ))^4 ≤ (A^4) i g)
    (u : ℕ → Fin n → ℝ) (hu : ∀ j, 0 ≤ u 0 j) (hg : 1/2 ≤ u 0 g)
    (t : ℕ) (ht : 3 ≤ t) (hw : t ≤ q^170 * k^2)
    (hstep : ∀ s, s < t → ∀ j, (∑ l, A j l * u s l) ≤ u (s+1) j) :
    ((q:ℝ)^2/2) / (crowd k : ℝ) < u t i := by
  have hQ : 512 ≤ (q:ℝ) := by exact_mod_cast (show 512 ≤ q by decide)
  have hq : 0 < (q:ℝ) := by linarith only [hQ]
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hsize : (n:ℝ) ≤ 3 * ((q:ℝ)^100 * k) := by exact_mod_cast hn
  obtain ⟨s,l,htime,hpath⟩ :
      ∃ s l : ℕ, t = 2*s+l ∧ 1/(8*(q:ℝ))^4 ≤ (A^l) i g := by
    by_cases he : (t-3) % 2 = 0
    · exact ⟨(t-3)/2, 3, by omega, h3⟩
    · exact ⟨(t-3)/2, 4, by omega, h4⟩
  have hs : (s:ℝ) ≤ (q:ℝ)^170 * (k:ℝ)^2 := by
    exact_mod_cast (show s ≤ q^170 * k^2 from (show s ≤ t by omega).trans hw)
  have hsurv : 2 * (s:ℝ) * ((16*(q:ℝ)^2)^2 / ((↑(q^100 * k):ℝ)^2)) ≤ 1 := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact survival_scale hQ hk' hs
  have hinit (j : Fin n) : (if j = g then (1:ℝ)/2 else 0) ≤ u 0 j := by
    split
    · next h => exact h.symm ▸ hg
    · exact hu j
  rw [htime] at hstep ⊢
  have hbound := (pulse_lower_bound hp hrow b hb (by positivity) htent hq
    h hquad s l i g hi hsurv hcol (by positivity) hpath u
    (by norm_num) hinit hstep).2
  rw [hdiag] at hbound
  refine lt_of_lt_of_le ?_ hbound
  unfold crowd crowdScale padScale
  push_cast
  exact signal_scale hQ hk' hn' hsize

#print axioms stage_pulse

end HK.Wire.Plan
