import Challenge
import PlanReset
import PlanWindow
import Blocks

/-! From a change of actual listening sets to the switch identities.
Only the designated left contacts need to be compared between the two
states. Their reflected counterparts cannot alter these pressure rows. -/

namespace HK.Wire.Plan

variable {k r u t N : ℕ} {hN : N+1 = middle k} {f g : Fin (N+1)}

theorem contact_iff_sites {a b : Fin (size k)}
    (ha : a.val = 7+2*pads k+4*r) (hb : b.val = a.val+2) :
    contact k r t ↔ b ∈ heard 1 (state k t) a := by
  constructor
  · rintro ⟨a',b',ha',hb',hh⟩
    have he : a' = a := Fin.ext (ha'.trans ha.symm)
    have he' : b' = b := Fin.ext (by omega)
    rwa [← he, ← he']
  · exact fun h => ⟨a,b,ha,hb,h⟩

/-- The two gaps form the entire distance tested by the new contact. -/
theorem contact_iff_span (hN : N+1 = middle k) (hx : UnitGeometry (state k t))
    (hf : f.val = 7+2*pads k+4*r) (hg : g.val = f.val+1) :
    contact k r t ↔ leftGap hN t f + leftGap hN t g ≤ 1 := by
  let e := halfGap (half_length hN)
  have he : (e g).castSucc = (e f).succ := Fin.ext hg
  have hval : (e g).succ.val = (e f).castSucc.val+2 := by
    change g.val+1 = f.val+2
    omega
  have hle : state k t (e f).castSucc ≤ state k t (e g).succ :=
    hx.strictMono.monotone (show (e f).castSucc.val ≤ (e g).succ.val by omega)
  rw [contact_iff_sites (a := (e f).castSucc) (b := (e g).succ) hf hval,
    heard, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    abs_of_nonneg (sub_nonneg.mpr hle)]
  change _ ↔ (state k t (e f).succ - state k t (e f).castSucc) +
    (state k t (e g).succ - state k t (e g).castSucc) ≤ 1
  rw [he, add_comm, sub_add_sub_cancel]

private theorem skip_unchanged (hr : r < k)
    (hs : OnlySkips k r (state k u)) (hs' : OnlySkips k (r+1) (state k (u+t)))
    (hprev : ∀ j, j < r → (contact k j u ↔ contact k j (u+t)))
    (a : Fin (2*middle k)) (ha : a.val < middle k)
    (hne : a.val ≠ 7+2*pads k+4*r) :
    skipWeight (weights k) 1 (state k (u+t)) a =
      skipWeight (weights k) 1 (state k u) a := by
  have hm : middle k = 8+2*pads k+4*k := rfl
  let b : Fin (size k) := ⟨a.val+2, by unfold size; omega⟩
  have hb : b.val = a.val+2 := rfl
  have hcast : a.castSucc.val = a.val := rfl
  have he : b ∈ heard 1 (state k (u+t)) a.castSucc ↔ b ∈ heard 1 (state k u) a.castSucc := by
    constructor
    · intro h
      obtain ⟨j,hj,hp⟩ := hs' a.castSucc b hb h
      have hx : a.castSucc.val = 7+2*pads k+4*j := by omega
      exact (contact_iff_sites hx hb).mp ((hprev j (by omega)).mpr
        ((contact_iff_sites hx hb).mpr h))
    · intro h
      obtain ⟨j,hj,hp⟩ := hs a.castSucc b hb h
      have hx : a.castSucc.val = 7+2*pads k+4*j := by omega
      exact (contact_iff_sites hx hb).mp ((hprev j hj).mp
        ((contact_iff_sites hx hb).mpr h))
  rw [skipWeight_eq _ _ _ a b hb, skipWeight_eq _ _ _ a b hb]
  simp only [he]

/-- Every left row outside the two altered gaps is unchanged. This also
covers the gap incident to the centre. -/
theorem stiffness_unchanged (hr : r < k)
    (hx : UnitGeometry (state k u)) (hy : UnitGeometry (state k (u+t)))
    (hs : OnlySkips k r (state k u)) (hs' : OnlySkips k (r+1) (state k (u+t)))
    (hprev : ∀ j, j < r → (contact k j u ↔ contact k j (u+t)))
    (a : Fin (2*middle k)) (ha : a.val < middle k)
    (hne : a.val ≠ 7+2*pads k+4*r) (hne' : a.val ≠ 8+2*pads k+4*r)
    (b : Fin (2*middle k)) :
    stiffness (weights k) 1 (state k (u+t)) a b =
      stiffness (weights k) 1 (state k u) a b := by
  rw [stiffness_contacts _ hy.near hy.far, stiffness_contacts _ hx.near hx.far]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j.val ≤ a.val ∧ a.val ≤ j.val+1
  · rw [skip_unchanged hr hs hs' hprev j (by omega) (by omega)]
  · rw [pairMask, if_neg h, mul_zero, mul_zero, zero_mul]

/-- Obtain the actual switch rows from the contact at the new state and
unchanged contact status for every earlier designation. -/
theorem SwitchRows.of_contact (hr : r < k)
    (hf : f.val = 7+2*pads k+4*r) (hg : g.val = f.val+1)
    (hx : UnitGeometry (state k u)) (hy : UnitGeometry (state k (u+t)))
    (hs : OnlySkips k r (state k u)) (hs' : OnlySkips k (r+1) (state k (u+t)))
    (hprev : ∀ j, j < r → (contact k j u ↔ contact k j (u+t)))
    (hhit : contact k r (u+t)) : SwitchRows hN u t f g := by
  let e := halfGap (half_length hN)
  have he (i : Fin (N+1)) : (e i).val = i.val := rfl
  have hk : 0 < k := by omega
  have hm : middle k = 8+2*pads k+4*k := rfl
  have hv : (e g).succ.val = (e f).val+2 := by rw [Fin.val_succ, he, he]; omega
  have hh : (e g).succ ∈ heard 1 (state k (u+t)) (e f).castSucc :=
    (contact_iff_sites hf hv).mp hhit
  have hn : skipWeight (weights k) 1 (state k (u+t)) (e f) ≠ 0 := by
    rw [skipWeight_eq _ _ _ (e f) (e g).succ hv, if_pos hh]
    exact (mul_pos (Nat.cast_pos.mpr (weights_pos hk _)) (Nat.cast_pos.mpr (weights_pos hk _))).ne'
  have block := block_sites (f := e f) (g := e g) hk hr hs' hg hn
  refine SwitchRows.of_pair ?_ (block.rows hy hs') ?_
  · intro i hi j
    have hlocal : (e i).val = f.val ∨ (e i).val = g.val := by rw [he]; omega
    have hmass : (weights k (e i).castSucc:ℝ) * weights k (e i).succ = (c:ℝ) := by
      rcases hi with rfl | rfl
      · rw [block.wL, block.wM, Nat.cast_one, one_mul]
      · rw [show (e i).castSucc = (e f).succ from Fin.ext hg, block.wM, block.wR,
          Nat.cast_one, mul_one]
    exact (unpaired_stiffness hx hs (e i) (by intro a ha b hb h₁ h₂; omega) j).trans
      (by rw [hmass])
  · intro i hi hi' j
    exact stiffness_unchanged hr hx hy hs hs' hprev (e i) (by rw [he]; omega)
      (by rw [he]; omega) (by rw [he]; omega) j

/-- A single actual contact restores the excess budget and seeds the
next two lower bounds without any assumptions on matrix coefficients. -/
theorem plan_reset (hr : r < k) (hf : f.val = 7+2*pads k+4*r) (hg : g.val = f.val+1)
    (hx : UnitGeometry (state k u)) (hy : UnitGeometry (state k (u+t)))
    (hs : OnlySkips k r (state k u)) (hs' : OnlySkips k (r+1) (state k (u+t)))
    (hprev : ∀ j, j < r → (contact k j u ↔ contact k j (u+t)))
    (hhit : contact k r (u+t))
    (hflo : floorPressure k ≤ leftPressure hN u t f)
    (hglo : floorPressure k ≤ leftPressure hN u t g)
    (he : excess (q:ℝ) (leftWeight hN u) (leftPressure hN u t) ≤ 1/(50*(q:ℝ))) :
    excess (q:ℝ) (leftWeight hN (u+t)) (leftPressure hN (u+t) 0) ≤ 2/(q:ℝ) ∧
      (q:ℝ)+1/2 ≤ leftPressure hN (u+t) 0 f ∧
      (q:ℝ)+1/2 ≤ leftPressure hN (u+t) 0 g := by
  have hk : 0 < k := by omega
  have hrows := SwitchRows.of_contact (hN := hN) hr hf hg hx hy hs hs' hprev hhit
  have hspan := (contact_iff_span hN hy hf hg).mp hhit
  exact ⟨hrows.reset hk hx hspan he, hrows.gain hk hflo hglo⟩

#print axioms plan_reset
#print axioms contact_iff_sites
#print axioms contact_iff_span
#print axioms stiffness_unchanged
#print axioms SwitchRows.of_contact

end HK.Wire.Plan
