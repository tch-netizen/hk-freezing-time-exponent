import Challenge
import PlanActivation
import WireMirror

/-! Extend the left gap tests to the entire symmetric chain and
transfer retained designated contacts to every listening set. -/

namespace HK.Wire.Plan

variable {k N r u v : ℕ}

private theorem small_left (hN : N+1 = middle k)
    (hpairs : ∀ f g : Fin (N+1), g.val = f.val+1 →
      leftGap hN v f + leftGap hN v g ≤ 1 → ∃ j < r, f.val = 7+2*pads k+4*j)
    (a b : Fin (size k)) (hb : b.val = a.val+2) (hl : b.val ≤ middle k)
    (hs : state k v b - state k v a ≤ 1) :
    ∃ j < r, a.val = 7+2*pads k+4*j := by
  let f : Fin (N+1) := ⟨a.val, by omega⟩
  let g : Fin (N+1) := ⟨a.val+1, by omega⟩
  let e := halfGap (half_length hN)
  have ha : (e f).castSucc = a := Fin.ext rfl
  have hz : (e g).succ = b := Fin.ext hb.symm
  have he : (e f).succ = (e g).castSucc := Fin.ext rfl
  apply hpairs f g rfl
  change (state k v (e f).succ - state k v (e f).castSucc) +
    (state k v (e g).succ - state k v (e g).castSucc) ≤ 1
  rw [ha, hz, he, add_comm, sub_add_sub_cancel]
  exact hs

private theorem centre_span (hk : 0 < k) (hN : N+1 = middle k)
    (a b : Fin (size k)) (ha : a.val+1 = middle k) (hb : b.val = middle k+1) :
    state k v b - state k v a =
      leftGap hN v (Fin.last N) + leftGap hN v (Fin.last N) := by
  let l := halfGap (half_length hN) (Fin.last N)
  have hl : l.val = N := rfl
  have hr : l.rev.val = N+1 := by rw [Fin.val_rev]; omega
  have h₁ : l.castSucc = a := Fin.ext (show l.val = a.val by omega)
  have h₂ : l.rev.succ = b := Fin.ext (show l.rev.val+1 = b.val by omega)
  have hmid : l.succ = l.rev.castSucc := Fin.ext (show l.val+1 = l.rev.val by omega)
  have he := state_gap_rev hk v l
  unfold gaps at he
  rw [h₁,h₂,hmid] at he
  change _ = (state k v l.succ - state k v l.castSucc) +
    (state k v l.succ - state k v l.castSucc)
  rw [h₁,hmid]
  linarith only [he]

/-- Tests at the current time only. No assumption that a previously
open or closed section stays in that state is needed. -/
theorem reflect_geometry (hk : 0 < k) (hN : N+1 = middle k) (v r : ℕ) (_hr : r ≤ k)
    (hadj : ∀ i, 0 < leftGap hN v i ∧ leftGap hN v i ≤ 1)
    (hcentre : 1 < leftGap hN v (Fin.last N) + leftGap hN v (Fin.last N))
    (hpairs : ∀ f g : Fin (N+1), g.val = f.val+1 →
      leftGap hN v f + leftGap hN v g ≤ 1 → ∃ j < r, f.val = 7+2*pads k+4*j) :
    UnitGeometry (state k v) ∧ OnlySkips k r (state k v) := by
  let allowed := fun p : ℕ => ∃ j < r,
    p = 7+2*pads k+4*j ∨ 2*middle k-(p+2) = 7+2*pads k+4*j
  have hm : middle k = 8+2*pads k+4*k := rfl
  have hsep (p : ℕ) (_hp : p+2 < 2*middle k) (h : allowed p) : ¬ allowed (p+1) := by
    obtain ⟨j,hj,he⟩ := h
    rintro ⟨l,hl,hf⟩
    omega
  have hgap (a : Fin (2*middle k)) :
      0 < gaps (state k v) a ∧ gaps (state k v) a ≤ 1 := by
    by_cases ha : a.val < middle k
    · exact hadj ⟨a.val, ha.trans_le hN.ge⟩
    · rw [← state_gap_rev hk v a]
      exact hadj ⟨a.rev.val, by rw [Fin.val_rev]; omega⟩
  have small (a b : Fin (size k)) (hb : b.val = a.val+2)
      (hs : state k v b - state k v a ≤ 1) : allowed a.val := by
    by_cases hl : b.val ≤ middle k
    · obtain ⟨j,hj,he⟩ := small_left hN hpairs a b hb hl hs
      exact ⟨j,hj,Or.inl he⟩
    by_cases hu : middle k ≤ a.val
    · have hb' : b.val < 2*middle k+1 := b.isLt
      have hrb : b.rev.val = 2*middle k-b.val := by
        rw [Fin.val_rev]
        change 2*middle k+1-(b.val+1) = _
        omega
      have hra : a.rev.val = 2*middle k-a.val := by
        rw [Fin.val_rev]
        change 2*middle k+1-(a.val+1) = _
        omega
      have hh : state k v a.rev - state k v b.rev ≤ 1 := by
        unfold state at hs ⊢
        linarith only [hs, evolve_rev hk zero_lt_one v a, evolve_rev hk zero_lt_one v b]
      obtain ⟨j,hj,he⟩ := small_left hN hpairs b.rev a.rev (by omega) (by omega) hh
      exact ⟨j,hj,Or.inr (by omega)⟩
    rw [centre_span hk hN a b (by omega) (by omega)] at hs
    exact False.elim (hcentre.not_le hs)
  refine ⟨UnitGeometry.of_template allowed hgap hsep ?_, ?_⟩
  · intro a b hb hn
    exact lt_of_not_ge fun h => hn (small a b hb h)
  · intro a b hb hh
    rw [hb]
    exact small a b hb ((le_abs_self _).trans (Finset.mem_filter.mp hh).2)

#print axioms reflect_geometry

private theorem heard_flip {x : Fin (size k) → ℝ} (i j : Fin (size k)) :
    j ∈ heard 1 x i ↔ i ∈ heard 1 x j := by
  simp only [heard, Finset.mem_filter, Finset.mem_univ, true_and, abs_sub_comm (x j)]

/-- Every retained left contact gives its reflected contact as well.
New contacts in the later profile are allowed. -/
theorem heard_inclusion (hk : 0 < k) (hold : UnitGeometry (state k u))
    (hnew : UnitGeometry (state k v)) (hskip : OnlySkips k r (state k u))
    (hretain : ∀ j, j < r → contact k j u → contact k j v) (i : Fin (size k)) :
    heard 1 (state k u) i ⊆ heard 1 (state k v) i := by
  have hpair (a b : Fin (size k)) (hb : b.val = a.val+2)
      (hh : b ∈ heard 1 (state k u) a) : b ∈ heard 1 (state k v) a := by
    obtain ⟨j,hj,hsite | hsite⟩ := hskip a b hb hh
    · exact (contact_iff_sites hsite hb).mp
        (hretain j hj ((contact_iff_sites hsite hb).mpr hh))
    · have hb' : b.val < 2*middle k+1 := b.isLt
      have hrb : b.rev.val = 7+2*pads k+4*j := by
        rw [Fin.val_rev]
        change 2*middle k+1-(b.val+1) = _
        omega
      have hra : a.rev.val = b.rev.val+2 := by
        rw [Fin.val_rev]
        change 2*middle k+1-(a.val+1) = _
        omega
      have h₁ : a.rev ∈ heard 1 (state k u) b.rev :=
        (heard_rev (evolve_rev hk zero_lt_one u) 1 b a).mpr ((heard_flip _ _).mp hh)
      have h₂ : a.rev ∈ heard 1 (state k v) b.rev :=
        (contact_iff_sites hrb hra).mp (hretain j hj ((contact_iff_sites hrb hra).mpr h₁))
      exact (heard_flip _ _).mpr ((heard_rev (evolve_rev hk zero_lt_one v) 1 b a).mp h₂)
  intro j hj
  rcases (hold.heard_iff i j).mp hj with h | ⟨h|h,_⟩
  · exact (hnew.heard_iff i j).mpr (Or.inl h)
  · exact hpair i j h hj
  · exact (heard_flip _ _).mpr (hpair j i h ((heard_flip _ _).mp hj))

#print axioms heard_inclusion

end HK.Wire.Plan
