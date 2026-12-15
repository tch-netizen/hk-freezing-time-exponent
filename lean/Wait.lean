import Challenge
import StagePulse
import PathBound

/-! Conditional spacing of consecutive activations. The initial excess
before clipping is measured above q−B/m, even at the cut-off rows. -/
namespace HK.Wire.Plan

noncomputable def floorPressure (k : ℕ) : ℝ :=
  (q:ℝ) - ((q:ℝ)^2/2) / (crowd k:ℝ)

theorem wait_between {k n t : ℕ} (hk : 2 ≤ k) (hn : n ≤ 3*(q^100*k))
    {A K : Matrix (Fin n) (Fin n) ℝ}
    (hp : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, (∑ j, A i j) ≤ 1)
    (b : Fin n → ℝ) (hb : ∀ j, b j ≤ 1)
    (htent : ∀ j, b j - (16*(q:ℝ)^2)^2 / (↑(q^100*k):ℝ)^2 ≤ ∑ l, A j l * b l)
    (h : A * K = K * A.transpose)
    (hquad : ∀ y : Fin n → ℝ, (q:ℝ) * (∑ j, y j ^ 2) ≤
      ∑ j, ∑ l, y j * K j l * y l)
    (i a d₀ g : Fin n) (hi : b i = 1)
    (hdiag : K i i = 2*(q:ℝ)) (hcol : ∀ j, j ≠ i → K j i = 0)
    (hii : 1/(8*(q:ℝ)) ≤ A i i) (hia : 1/(8*(q:ℝ)) ≤ A i a)
    (had : 1/(8*(q:ℝ)) ≤ A a d₀) (hdg : 1/(8*(q:ℝ)) ≤ A d₀ g)
    (hdist : i.val = g.val+3)
    (hlocal : ∀ j : Fin n, j.val ≤ i.val+1 → i.val ≤ j.val+1 →
      (∑ l, A j l) = 1)
    (hsupp : ∀ j : Fin n, j.val ≤ i.val+1 → i.val ≤ j.val+1 →
      ∀ l : Fin n, 0 < A j l → l.val ≤ j.val+1 ∧ j.val ≤ l.val+1)
    (F : ℕ → Fin n → ℝ) (hlow : ∀ j, floorPressure k ≤ F 0 j)
    (hg : (q:ℝ)+1/2 ≤ F 0 g)
    (hinit : ∀ j : Fin n, g.val ≤ j.val → j.val ≤ i.val+2 → (q:ℝ) < F 0 j)
    (hstep : ∀ s, s < t → ∀ j, (∑ l, A j l * (F s l - floorPressure k)) ≤
      F (s+1) j - floorPressure k)
    (hend : F t i ≤ (q:ℝ)) : q^170*k^2 < t := by
  by_contra! hshort
  by_cases hsmall : t ≤ 2
  · apply not_lt_of_ge hend
    refine early_pressure i g hdist hp hlocal hsupp F hinit t hsmall ?_
    intro s hs j hj hj'
    have hh := hstep s hs j
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hlocal j (by omega) (by omega), one_mul] at hh
    exact (sub_le_sub_iff_right _).mp hh
  · obtain ⟨h₃,h₄⟩ := path_bounds hp i a d₀ g hii hia had hdg
    have hpos : 0 ≤ ((q:ℝ)^2/2)/(crowd k:ℝ) := by positivity
    have hbig := stage_pulse hk hn hp hrow b hb htent h hquad i g hi hdiag hcol h₃ h₄
      (fun s j => F s j - floorPressure k)
      (fun j => sub_nonneg.mpr (hlow j))
      (by unfold floorPressure; linarith only [hg, hpos]) t (by omega) hshort hstep
    unfold floorPressure at hbig
    linarith only [hbig, hend]

#print axioms wait_between

end HK.Wire.Plan
