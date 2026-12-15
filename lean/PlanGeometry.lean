import Challenge
import GapBand
import ReflectGeometry

/-! The numerical bands certify the graph at the new profile. Earlier
activated pairs persist, and only the first remaining designation can
acquire a new two-step link. -/

namespace HK.Wire.Plan

variable {k r u N : ℕ} {hN : N+1 = middle k}

private theorem narrow_pair {i j : ℕ} (hf : Narrow k i) (hg : Narrow k j)
    (he : j = i+1) : ∃ s < k, i = 7+2*pads k+4*s := by
  rcases hf with h | h | ⟨a,ha,hm⟩ <;> rcases hg with h' | h' | ⟨b,hb,hn⟩ <;>
    first | omega | exact ⟨a,ha,by omega⟩

theorem GapBand.short_pair {i j : ℕ} {a b : ℝ} (hf : GapBand k i a) (hg : GapBand k j b)
    (he : j = i+1) (ht : a+b ≤ 1) : ∃ s < k, i = 7+2*pads k+4*s := by
  have hi : i ≠ 0 := by
    intro h
    linarith only [hf.first h, hg.second (by omega), ht]
  have hj : j ≠ 0 := by omega
  refine narrow_pair ?_ ?_ he
  · by_contra hn
    linarith only [hf.wide hi hn, hg.short hj, ht]
  · by_contra hn
    linarith only [hg.wide hj hn, hf.short hi, ht]

namespace GeometryInput

/-- The two gaps meeting at the fixed centre are wide enough even
when the next switch lies in the last section. -/
theorem centre_span (h : GeometryInput hN r u) :
    1 < leftGap hN (u+1) (Fin.last N) + leftGap hN (u+1) (Fin.last N) := by
  have hm : middle k = 8+2*pads k+4*k := rfl
  have he : (Fin.last N).val = N := Fin.val_last _
  have hn : ¬ Narrow k (Fin.last N).val := by
    rintro (h₂ | h₅ | ⟨a,ha,hs⟩) <;> omega
  linarith only [(h.band (Fin.last N)).wide (by omega) hn]

/-- The strict suffix excludes all later designations. -/
theorem short_pair (h : GeometryInput hN r u) (f g : Fin (N+1))
    (hg : g.val = f.val+1) (ht : leftGap hN (u+1) f + leftGap hN (u+1) g ≤ 1) :
    ∃ j < r+1, f.val = 7+2*pads k+4*j := by
  obtain ⟨j,hj,hf⟩ := (h.band f).short_pair (h.band g) hg ht
  refine ⟨j, ?_, hf⟩
  by_contra! hr
  have hp := open_pressure (show r ≤ j by omega) hj h.geometry h.skips hN f g hf hg 1
  have hs := (unopened_span (by norm_num [q] : 0 < (q:ℝ))
    (hp f (.inl rfl)) (hp g (.inr rfl))).mp ht
  linarith only [hs, h.strict f (by omega), h.strict g (by omega)]

/-- Any active two-step link in the left half still has span at most one.
This uses the two tentative upper bounds on the activated block. -/
theorem active_span (h : GeometryInput hN r u) (f g : Fin (N+1))
    (hg : g.val = f.val+1)
    (hh : (halfGap (half_length hN) g).succ ∈
      heard 1 (state k u) (halfGap (half_length hN) f).castSucc) :
    leftGap hN (u+1) f + leftGap hN (u+1) g ≤ 1 := by
  let e := halfGap (half_length hN)
  have hk := Nat.zero_lt_of_lt h.rank
  have hp := skip_positive (weights_pos hk) (e f) (e g) hg hh
  rw [stiffness_next _ h.geometry.near h.geometry.far _ _ hg] at hp
  exact (h.paired f g (block_rows hk h.rank.le h.geometry h.skips hg hp.ne')).1

/-- Preservation follows already from the left gap estimates, without
assuming a shape for the new graph. -/
theorem retain (h : GeometryInput hN r u) (j : ℕ) (hj : j < r) :
    contact k j u → contact k j (u+1) := by
  have hm : middle k = 8+2*pads k+4*k := rfl
  have hj' := hj.trans h.rank
  let f : Fin (N+1) := ⟨7+2*pads k+4*j, by omega⟩
  let g : Fin (N+1) := ⟨8+2*pads k+4*j, by omega⟩
  have hf : f.val = 7+2*pads k+4*j := rfl
  have hg : g.val = f.val+1 := by dsimp [f,g]; omega
  let e := halfGap (half_length hN)
  have hb : (e g).succ.val = (e f).castSucc.val+2 := by
    change g.val+1 = f.val+2
    omega
  intro he
  have hh := (contact_iff_sites (a := (e f).castSucc) hf hb).mp he
  have hpos := add_pos (h.band f).adjacent.1 (h.band g).adjacent.1
  apply (contact_iff_sites (a := (e f).castSucc) hf hb).mpr
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change |state k (u+1) (halfGap (half_length hN) g).succ -
    state k (u+1) (halfGap (half_length hN) f).castSucc| ≤ 1
  rw [← span_gaps hN f g hg, abs_of_pos hpos]
  exact h.active_span f g hg hh

#print axioms GapBand.short_pair
#print axioms centre_span
#print axioms GeometryInput.short_pair
#print axioms active_span
#print axioms retain


/-- On the full symmetric chain there is at most one newly eligible
designation on either side. -/
theorem «next» (h : GeometryInput hN r u) :
    UnitGeometry (state k (u+1)) ∧ OnlySkips k (r+1) (state k (u+1)) :=
  reflect_geometry (Nat.zero_lt_of_lt h.rank) hN (u+1) (r+1) h.rank
    (fun i => (h.band i).adjacent) h.centre_span h.short_pair

/-- Every previous neighbour is retained, on either side of the centre. -/
theorem keep (h : GeometryInput hN r u) (i : Fin (size k)) :
    heard 1 (state k u) i ⊆ heard 1 (state k (u+1)) i :=
  heard_inclusion (Nat.zero_lt_of_lt h.rank) h.geometry h.next.1 h.skips h.retain i

/-- If the next designation has not switched, all two-step contacts
remain within the earlier list. -/
theorem unchanged (h : GeometryInput hN r u) (hn : ¬ contact k r (u+1)) :
    OnlySkips k r (state k (u+1)) := by
  refine (reflect_geometry (Nat.zero_lt_of_lt h.rank) hN (u+1) r h.rank.le
    (fun i => (h.band i).adjacent) h.centre_span ?_).2
  intro f g hg ht
  obtain ⟨j,hj,hf⟩ := h.short_pair f g hg ht
  refine ⟨j,?_,hf⟩
  have hne : j ≠ r := by
    intro he
    subst j
    exact hn ((contact_iff_span hN h.next.1 hf hg).mpr ht)
  omega

theorem heard_same (h : GeometryInput hN r u)
    (hprev : ∀ j, j < r → contact k j u) (hn : ¬ contact k r (u+1)) (i : Fin (size k)) :
    heard 1 (state k (u+1)) i = heard 1 (state k u) i :=
  Finset.Subset.antisymm
    (heard_inclusion (Nat.zero_lt_of_lt h.rank) h.next.1 h.geometry (h.unchanged hn)
      (fun j hj _ => hprev j hj) i) (h.keep i)

/-- When every earlier designation is active, absence of the next
contact fixes both matrices for one more update. -/
theorem same (h : GeometryInput hN r u)
    (hprev : ∀ j, j < r → contact k j u) (hn : ¬ contact k r (u+1)) :
    stiffness (weights k) 1 (state k (u+1)) = stiffness (weights k) 1 (state k u) ∧
    mobility (weights k) 1 (state k (u+1)) = mobility (weights k) 1 (state k u) := by
  have he := h.heard_same hprev hn
  have hl (i j : Fin (size k)) :
      link (weights k) 1 (state k (u+1)) i j = link (weights k) 1 (state k u) i j := by
    have hh : j ∈ heard 1 (state k (u+1)) i ↔ j ∈ heard 1 (state k u) i := by rw [he i]
    simp only [heard, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    simp only [link, hh]
  constructor
  · unfold stiffness
    simp only [hl]
  · funext i
    unfold mobility
    rw [he i]

#print axioms GeometryInput.next
#print axioms keep
#print axioms unchanged
#print axioms heard_same
#print axioms same

end GeometryInput
end HK.Wire.Plan
