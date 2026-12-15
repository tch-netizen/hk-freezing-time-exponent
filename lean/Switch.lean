import Challenge
import History

/-! A switch can reset the stage only after paying the elapsed time.
This file counts the waits without assuming a future switching time. -/
namespace HK.Wire.Plan

variable {N k r u t : ℕ} {hN : N+1 = middle k} {f g : Fin (N+1)}

theorem elapsed_rank (hk : 2 ≤ k) (hr : r < k) (hu : (r-1)*k^2 ≤ u)
    (hw : 0 < r → q^170*k^2 < t+1) (ht : 2*(u+t+1) ≤ k^3) :
    r*k^2 ≤ u+t+1 ∧ r+1 < k := by
  by_cases h : r = 0
  · subst r; simp; omega
  have ht' : k^2 < t+1 := lt_of_le_of_lt
    (Nat.le_mul_of_pos_left _ (show 0 < q^170 from Nat.pow_pos (by decide))) (hw (by omega))
  have he : r*k^2 = (r-1)*k^2 + k^2 := by
    rw [← Nat.succ_mul, show (r-1).succ = r by omega]
  have he' : r*k^2 < u+t+1 := by omega
  refine ⟨he'.le,?_⟩
  apply lt_of_not_ge
  intro hh
  have hkr : k ≤ 2*r := hh.trans (by omega)
  have hl := Nat.mul_le_mul_right (k^2) hkr
  rw [mul_assoc 2 r, ← pow_succ' k] at hl
  exact (Nat.not_lt.mpr (ht.trans hl)) (Nat.mul_lt_mul_of_pos_left he' (by decide))

structure Hit (hN : N+1 = middle k) (r u t : ℕ) (f g : Fin (N+1)) : Prop where
  rows : SwitchRows hN u (t+1) f g
  span : leftGap hN (u+t+1) f + leftGap hN (u+t+1) g ≤ 1
  budget : excess (q:ℝ) (leftWeight hN u) (leftPressure hN u (t+1)) ≤ 1/(50*(q:ℝ))
  cap : ∀ i, leftPressure hN u (t+1) i ≤ (q:ℝ)+3/50
  signal : ∀ i, f ≤ i → (q:ℝ) < leftPressure hN (u+t+1) 0 i
  order : Monotone fun i => min (leftPressure hN (u+t+1) 0 i - (q:ℝ)) 0
  pulse : (q:ℝ)+1/2 ≤ leftPressure hN (u+t+1) 0 g
  wait : 0 < r → q^170*k^2 < t+1

set_option maxHeartbeats 1200000 in
theorem History.hit (h : History hN r u t) (hk : 2 ≤ k)
    (hg : GeometryInput hN r (u+t)) (hc : contact k r (u+t+1))
    (hf : f.val = 7+2*pads k+4*r) (hn : g.val = f.val+1) :
    Hit hN r u t f g := by
  have hk' : 0 < k := by omega
  obtain ⟨hy,hs⟩ := hg.next
  have hprev (j : ℕ) (hj : j < r) : contact k j u ↔ contact k j (u+(t+1)) :=
    iff_of_true (h.earlier j hj) (hg.retain j hj (h.current j hj))
  have hw := SwitchRows.of_contact (hN := hN) (t := t+1) h.rank hf hn h.start.geometry hy
    h.start.skips hs hprev hc
  have hspan := (contact_iff_span (t := u+(t+1)) hN hy hf hn).mp hc
  have hpair : leftPressure hN u (t+1) f + leftPressure hN u (t+1) g ≤ 2*(q:ℝ) := by
    rw [hw.before_pressure f (.inl rfl), hw.before_pressure g (.inr rfl), ← mul_add]
    exact mul_le_of_le_one_right (by positivity) hspan
  have hclip := clip_stage hk' h.rank.le h.start.geometry h.start.skips hN h.through h.ordered
  have hright (i : Fin (N+1)) (hi : g ≤ i) : (q:ℝ) < leftPressure hN u (t+1) i :=
    h.start.strict h.rank h.above h.through i (by omega)
  obtain ⟨hwait,he,hcap⟩ := h.start.finish hk h.rank h.through f g hf hclip hpair
    (hright g le_rfl)
  have hlo (i) : floorPressure k ≤ leftPressure hN u (t+1) i := by
    rw [h.pull]
    exact h.tentative i
  obtain ⟨hhi,horder⟩ := hw.ordered hk' (hlo f) (hlo g) hclip (fun i hi => hright i hi.le)
  exact ⟨hw,hspan,he,hcap,hhi,horder,(hw.gain hk' (hlo f) (hlo g)).2,hwait⟩

theorem History.restart (h : History hN r u t) (hk : 2 ≤ k)
    (hg : GeometryInput hN r (u+t)) (hc : contact k r (u+t+1))
    (hf : f.val = 7+2*pads k+4*r) (hn : g.val = f.val+1)
    (ha : Hit hN r u t f g) (ht : 2*(u+t+1) ≤ k^3) :
    History hN (r+1) (u+t+1) 0 := by
  obtain ⟨hd,hr⟩ := elapsed_rank hk h.rank h.spent ha.wait ht
  obtain ⟨hy,hs⟩ := hg.next
  have hnew (j : ℕ) (hj : j < r+1) : contact k j (u+t+1) := by
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hj'
    · exact hc
    · exact hg.retain j hj' (h.current j hj')
  have hb := ha.rows.reset (by omega) h.start.geometry ha.span ha.budget
  have hl : Launch hN (r+1) (u+t+1) :=
    ⟨hy,hs,by omega,hb,fun _ => ⟨g,by omega,ha.pulse,fun i hi => ha.signal i (by omega)⟩⟩
  exact ⟨hr,by simpa using hd,hl,ha.order,fun i hi => ha.signal i (by omega),
    hnew,hnew,stable_zero _ _,⟨rfl,rfl⟩,hy,hs,h.next_lower hg,h.next_upper⟩

#print axioms elapsed_rank
#print axioms History.hit
#print axioms History.restart

end HK.Wire.Plan
