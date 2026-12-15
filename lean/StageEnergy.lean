import Challenge
import Reset
import StageTail
import RightRow
import Clipped

/-! Control of pressure excess between two consecutive switches on one
half of the plan. The final step is still evaluated with the old graph. -/

namespace HK.Wire.Plan

variable {N k : ℕ} {P : Matrix (Fin (N+1)) (Fin (N+1)) ℝ}
    {w w' G : Fin (N+1) → ℝ}

/-- Even the first designated pair is close enough to the centre for
the suffix bound. Its left gap has index `7+2*pads k`. -/
theorem stage_position (hN : N+1 = middle k) {f : Fin (N+1)}
    (hf : 7+2*pads k ≤ f.val) : N ≤ f.val + (4*k+2) := by
  unfold middle at hN
  omega

/-- Clipped order and the two switching tests force all positive
excess into the strict suffix of the switching gap. -/
theorem stage_support (F : Fin (N+1) → ℝ) (f g : Fin (N+1))
    (hplace : N ≤ f.val + (4*k+2))
    (hclip : Monotone fun i => min (F i - (q:ℝ)) 0)
    (hs : F f + F g ≤ 2*(q:ℝ)) (hg : (q:ℝ) < F g) :
    let S := Finset.univ.filter fun i => f < i
    S.card ≤ 4*k+2 ∧ 0 ∉ S ∧
      ∀ i, i ∉ S → max (F i - (q:ℝ)) 0 = 0 := by
  let S := Finset.univ.filter fun i => f < i
  have hcard : S.card ≤ (Finset.range (4*k+2)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin (N+1) => i.val - (f.val+1))
    · intro i hi
      have hfi : f < i := (Finset.mem_filter.mp hi).2
      apply Finset.mem_range.mpr
      omega
    · intro i hi j hj he
      have hfi : f < i := (Finset.mem_filter.mp hi).2
      have hfj : f < j := (Finset.mem_filter.mp hj).2
      change i.val - (f.val+1) = j.val - (f.val+1) at he
      exact Fin.ext (by omega)
  rw [Finset.card_range] at hcard
  refine ⟨hcard, fun hz => ?_, ?_⟩
  · have hz' : f < 0 := (Finset.mem_filter.mp hz).2
    exact Nat.not_lt_zero f.val hz'
  · intro i hi
    have hif : i ≤ f := le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    obtain ⟨hf, hpre⟩ := switch_prefix F f g hclip hs hg
    exact max_eq_right (sub_nonpos.mpr ((hpre i hif).trans hf.le))

/-- At the tentative switch the old-graph excess is small, and no
component exceeds the threshold by more than `3/50`. -/
theorem stage_terminal
    (hk : 0 < k) (hN : N+1 = middle k)
    (hp : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, (∑ j, P i j) = 1)
    (hw : ∀ i, 0 < w i) (hinv : ∀ j, (∑ i, w i * P i j) = w j)
    (hwlo : ∀ i, i ≠ 0 → 1/(3*(q:ℝ)) ≤ w i)
    (hwhi : ∀ i, w i ≤ 1/(q:ℝ))
    (hcol : ∀ i, w 0 * P 0 i ≤ w i * (1/200))
    (next : Fin (N+1) → Fin (N+1))
    (hn : ∀ j, j ≠ 0 → j.val < N → (next j).val = j.val + 1)
    (htrans : ∀ i, i ≠ 0 → i.val < N →
      1/(72*(q:ℝ)^3) ≤ w (next i) * P (next i) i * P i i)
    (t : ℕ) (ht : q^170*k^2 < t)
    (F : ℕ → Fin (N+1) → ℝ)
    (hinit : excess (q:ℝ) w (F 0) ≤ 2/(q:ℝ))
    (hstep : ∀ s, s < t → ∀ i, F (s+1) i ≤ ∑ j, P i j * F s j)
    (f g : Fin (N+1)) (hplace : N ≤ f.val + (4*k+2))
    (hclip : Monotone fun i => min (F t i - (q:ℝ)) 0)
    (hs : F t f + F t g ≤ 2*(q:ℝ)) (hg : (q:ℝ) < F t g) :
    excess (q:ℝ) w (F t) ≤ 1/(50*(q:ℝ)) ∧
      ∀ i, F t i ≤ (q:ℝ) + 3/50 := by
  let S := Finset.univ.filter fun i => f < i
  let u := fun s i => max (F s i - (q:ℝ)) 0
  obtain ⟨hcard, hz, hsupp⟩ := stage_support (F t) f g hplace hclip hs hg
  have hpos (s : ℕ) (i : Fin (N+1)) : 0 ≤ u s i := le_max_right _ _
  have hu (s : ℕ) (hs' : s < t) (i : Fin (N+1)) :
      u (s+1) i ≤ ∑ j, P i j * u s j :=
    excess_row hp hrow (hstep s hs') i
  obtain ⟨hmass, hcap⟩ := stage_tail hk hN hp hrow hw hinv hwlo hwhi hcol
    S hcard next hn htrans t ht u (hpos 0) hinit hu hsupp
  refine ⟨hmass, fun i => ?_⟩
  have hi : F t i - (q:ℝ) ≤ 3/50 := (le_max_left _ _).trans (hcap hz (hpos t) i)
  exact (sub_le_iff_le_add'.mp hi)

/-- One complete stage restores the initial bound on excess after
updating both the two switching pressures and their weights. -/
theorem stage_energy
    (hk : 0 < k) (hN : N+1 = middle k)
    (hp : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, (∑ j, P i j) = 1)
    (hw : ∀ i, 0 < w i) (hinv : ∀ j, (∑ i, w i * P i j) = w j)
    (hwlo : ∀ i, i ≠ 0 → 1/(3*(q:ℝ)) ≤ w i)
    (hwhi : ∀ i, w i ≤ 1/(q:ℝ))
    (hcol : ∀ i, w 0 * P 0 i ≤ w i * (1/200))
    (next : Fin (N+1) → Fin (N+1))
    (hn : ∀ j, j ≠ 0 → j.val < N → (next j).val = j.val + 1)
    (htrans : ∀ i, i ≠ 0 → i.val < N →
      1/(72*(q:ℝ)^3) ≤ w (next i) * P (next i) i * P i i)
    (t : ℕ) (ht : q^170*k^2 < t)
    (F : ℕ → Fin (N+1) → ℝ)
    (hinit : excess (q:ℝ) w (F 0) ≤ 2/(q:ℝ))
    (hstep : ∀ s, s < t → ∀ i, F (s+1) i ≤ ∑ j, P i j * F s j)
    (f g : Fin (N+1)) (hplace : N ≤ f.val + (4*k+2))
    (hclip : Monotone fun i => min (F t i - (q:ℝ)) 0)
    (hs : F t f + F t g ≤ 2*(q:ℝ)) (hg : (q:ℝ) < F t g)
    (hw' : ∀ i, 0 < w' i) (hwle : ∀ i, w' i ≤ w i)
    (hwf : w' f ≤ 1/(2*(q:ℝ)+2)) (hwg : w' g ≤ 1/(2*(q:ℝ)+2))
    (hf' : G f ≤ F t f + 1) (hg' : G g ≤ F t g + 1)
    (hrest : ∀ i, i ≠ f → i ≠ g → G i ≤ F t i) :
    excess (q:ℝ) w (F t) ≤ 1/(50*(q:ℝ)) ∧
      (∀ i, F t i ≤ (q:ℝ) + 3/50) ∧ excess (q:ℝ) w' G ≤ 2/(q:ℝ) := by
  obtain ⟨he, hcap⟩ := stage_terminal hk hN hp hrow hw hinv hwlo hwhi hcol
    next hn htrans t ht F hinit hstep f g hplace hclip hs hg
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by decide : 0 < q)
  exact ⟨he, hcap, reset_switch hq f g hw' hwle hwf hwg hf' hg' hrest he⟩

#print axioms stage_position
#print axioms stage_support
#print axioms stage_terminal
#print axioms stage_energy

end HK.Wire.Plan
