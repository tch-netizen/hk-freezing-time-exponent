import Challenge
import Layout
import Geometry
import Contact

/-! Masses and listening sets at a designated two-gap contact. -/

namespace HK.Wire.Plan

variable {k r : ℕ} {x : Fin (size k) → ℝ}
    {f g : Fin (2*middle k)}

/-- The designated starting positions on both halves have a common
residue modulo four. Thus two active triples cannot share a site. -/
theorem OnlySkips.residue (hs : OnlySkips k r x) (a b : Fin (size k))
    (hb : b.val = a.val+2) (he : b ∈ heard 1 x a) :
    a.val % 4 = (7+2*pads k) % 4 := by
  obtain ⟨u, _, hu⟩ := hs a b hb he
  have hm : middle k = 8+2*pads k+4*k := rfl
  have hb' : b.val < 2*middle k+1 := b.isLt
  omega

theorem OnlySkips.bounds (hr : r ≤ k) (hs : OnlySkips k r x) (a b : Fin (size k))
    (hb : b.val = a.val+2) (he : b ∈ heard 1 x a) :
    7+2*pads k ≤ a.val ∧ b.val+7+2*pads k ≤ 2*middle k ∧
      (b.val+3 ≤ middle k ∨ middle k+3 ≤ a.val) := by
  obtain ⟨u, hu, h⟩ := hs a b hb he
  have hm : middle k = 8+2*pads k+4*k := rfl
  have hb' : b.val < 2*middle k+1 := b.isLt
  omega

private theorem singleton_site (a : Fin (size k)) (ha : 7 ≤ a.val)
    (ha' : a.val+7 ≤ 2*middle k) (ho : a.val % 2 = 1) : weights k a = 1 := by
  have hl : 7 ≤ min a.val (2*middle k-a.val) := by omega
  have hm : min a.val (2*middle k-a.val) % 2 = 1 := by omega
  unfold weights leftMass
  split_ifs <;> omega

private theorem flank_site (a : Fin (size k)) (ha : 7 ≤ a.val)
    (ha' : a.val+7 ≤ 2*middle k) (ho : a.val % 4 = (6+2*pads k) % 4) :
    weights k a = d := by
  have hl : 7 ≤ min a.val (2*middle k-a.val) := by omega
  have hr : middle k = 8+2*pads k+4*k := rfl
  have he : min a.val (2*middle k-a.val) % 2 ≠ 1 := by omega
  have hm : ¬ (8+2*pads k ≤ min a.val (2*middle k-a.val) ∧
      min a.val (2*middle k-a.val) < middle k ∧
      (min a.val (2*middle k-a.val) - (8+2*pads k)) % 4 = 0) := by omega
  unfold weights leftMass
  split_ifs <;> first | rfl | omega

private theorem middle_site (a : Fin (size k)) (ha : 8+2*pads k ≤ a.val)
    (ha' : a.val+8+2*pads k ≤ 2*middle k) (hmid : a.val ≠ middle k)
    (ho : a.val % 4 = (8+2*pads k) % 4) : weights k a = c := by
  have hr : middle k = 8+2*pads k+4*k := rfl
  have hl : 8+2*pads k ≤ min a.val (2*middle k-a.val) := by omega
  have hh : min a.val (2*middle k-a.val) < middle k := by omega
  have he : min a.val (2*middle k-a.val) % 2 ≠ 1 := by omega
  have hm : (min a.val (2*middle k-a.val) - (8+2*pads k)) % 4 = 0 := by omega
  unfold weights leftMass
  split_ifs <;> first | rfl | omega

/-- All five sites needed to compute the mobilities of the middle three.
The two remote masses are specified by index to avoid boundary casts. -/
structure BlockSites (k : ℕ) (x : Fin (size k) → ℝ) (f g : Fin (2*middle k)) : Prop where
  next : g.val = f.val+1
  hit : g.succ ∈ heard 1 x f.castSucc
  lo : 7+2*pads k ≤ f.val
  hi : g.val+8+2*pads k ≤ 2*middle k
  side : g.val+4 ≤ middle k ∨ middle k+3 ≤ f.val
  before : ∀ a : Fin (size k), a.val+1 = f.val → weights k a = d
  wL : weights k f.castSucc = 1
  wM : weights k f.succ = c
  wR : weights k g.succ = 1
  after : ∀ a : Fin (size k), a.val = g.val+2 → weights k a = d
  unit : skipWeight (weights k) 1 x f = 1

theorem block_sites (hk : 0 < k) (hr : r ≤ k) (hs : OnlySkips k r x)
    (hfg : g.val = f.val+1) (hn : skipWeight (weights k) 1 x f ≠ 0) :
    BlockSites k x f g := by
  have hL : f.castSucc.val = f.val := rfl
  have hM : f.succ.val = f.val+1 := rfl
  have hR : g.succ.val = f.val+2 := by rw [Fin.val_succ, hfg]
  have hh : g.succ ∈ heard 1 x f.castSucc := by
    rw [skipWeight_eq _ _ _ _ g.succ hR] at hn
    exact by_contra fun h => hn (if_neg h)
  obtain ⟨hl, hu, hside⟩ := hs.bounds hr f.castSucc g.succ hR hh
  have hres := hs.residue f.castSucc g.succ hR hh
  have hp : 0 < pads k := Nat.mul_pos (Nat.pow_pos (by decide : 0 < q)) hk
  have hwL := singleton_site f.castSucc (by omega) (by omega) (by omega)
  have hwR := singleton_site g.succ (by omega) (by omega) (by omega)
  refine ⟨hfg, hh, hl, by omega, by omega, ?_, hwL, ?_, hwR, ?_, ?_⟩
  · intro a ha
    exact flank_site a (by omega) (by omega) (by omega)
  · exact middle_site f.succ (by omega) (by omega) (by omega) (by omega)
  · intro a ha
    exact flank_site a (by omega) (by omega) (by omega)
  · rw [skipWeight_eq _ _ _ _ g.succ hR, if_pos hh, hwL, hwR]
    norm_num

private theorem contact_options (hx : UnitGeometry x) (hs : OnlySkips k r x)
    (i j : Fin (size k)) (h : j ∈ heard 1 x i) :
    (j.val ≤ i.val+1 ∧ i.val ≤ j.val+1) ∨
      (j.val = i.val+2 ∧ i.val % 4 = (7+2*pads k) % 4) ∨
      (i.val = j.val+2 ∧ j.val % 4 = (7+2*pads k) % 4) := by
  rcases (hx.heard_iff i j).mp h with ha | ⟨he|he,hd⟩
  · exact Or.inl ha
  · exact Or.inr (Or.inl ⟨he, hs.residue i j he h⟩)
  · have h' : i ∈ heard 1 x j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (abs_sub_comm _ _).le.trans hd⟩
    exact Or.inr (Or.inr ⟨he, hs.residue j i he h'⟩)

/-- Exact listening sets, including both endpoints of the extra contact.
The central site still hears precisely three sites. -/
theorem BlockSites.listening (b : BlockSites k x f g) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) (a z : Fin (size k))
    (ha : a.val+1 = f.val) (hz : z.val = g.val+2) :
    heard 1 x f.castSucc = {a, f.castSucc, f.succ, g.succ} ∧
    heard 1 x f.succ = {f.castSucc, f.succ, g.succ} ∧
    heard 1 x g.succ = {f.castSucc, f.succ, g.succ, z} := by
  have hfg := b.next
  have hL : f.castSucc.val = f.val := rfl
  have hM : f.succ.val = f.val+1 := rfl
  have hR : g.succ.val = f.val+2 := by rw [Fin.val_succ, hfg]
  have hres := hs.residue f.castSucc g.succ hR b.hit
  have hrev : f.castSucc ∈ heard 1 x g.succ := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (abs_sub_comm _ _).le.trans (Finset.mem_filter.mp b.hit).2⟩
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> simp only [Finset.mem_insert, Finset.mem_singleton]
  · constructor
    · intro hj
      have h := contact_options hx hs f.castSucc j hj
      simp only [Fin.ext_iff]
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact (hx.heard_iff _ _).mpr (Or.inl (by omega))
      · exact (hx.heard_iff _ _).mpr (Or.inl (by omega))
      · exact (hx.heard_iff _ _).mpr (Or.inl (by omega))
      · exact b.hit
  · constructor
    · intro hj
      have h := contact_options hx hs f.succ j hj
      simp only [Fin.ext_iff]
      omega
    · rintro (rfl | rfl | rfl) <;> exact (hx.heard_iff _ _).mpr (Or.inl (by omega))
  · constructor
    · intro hj
      have h := contact_options hx hs g.succ j hj
      simp only [Fin.ext_iff]
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact hrev
      · exact (hx.heard_iff _ _).mpr (Or.inl (by omega))
      · exact (hx.heard_iff _ _).mpr (Or.inl (by omega))
      · exact (hx.heard_iff _ _).mpr (Or.inl (by omega))

theorem BlockSites.mobilities (b : BlockSites k x f g) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) :
    mobility (weights k) 1 x f.castSucc = 1/((c:ℝ)+d+2) ∧
    mobility (weights k) 1 x f.succ = 1/((c:ℝ)*((c:ℝ)+2)) ∧
    mobility (weights k) 1 x g.succ = 1/((c:ℝ)+d+2) := by
  have hlo := b.lo
  have hhi := b.hi
  have hfg := b.next
  let a : Fin (size k) := ⟨f.val-1, by unfold size; omega⟩
  let z : Fin (size k) := ⟨g.val+2, by unfold size; omega⟩
  have ha : a.val+1 = f.val := Nat.sub_add_cancel (by omega)
  have hz : z.val = g.val+2 := rfl
  have hL : f.castSucc.val = f.val := rfl
  have hM : f.succ.val = f.val+1 := rfl
  have hR : g.succ.val = f.val+2 := by rw [Fin.val_succ, hfg]
  obtain ⟨h₁,h₂,h₃⟩ := b.listening hx hs a z ha hz
  unfold mobility
  rw [h₁, h₂, h₃]
  have haL : a ∉ ({f.castSucc, f.succ, g.succ} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hLM : f.castSucc ∉ ({f.succ, g.succ} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hMR : f.succ ∉ ({g.succ} : Finset _) := by
    simp only [Finset.mem_singleton, Fin.ext_iff]; omega
  have hLM' : f.castSucc ∉ ({f.succ, g.succ, z} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hMR' : f.succ ∉ ({g.succ, z} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hRz : g.succ ∉ ({z} : Finset _) := by
    simp only [Finset.mem_singleton, Fin.ext_iff]; omega
  erw [Finset.sum_insert haL, Finset.sum_insert hLM, Finset.sum_insert hMR,
    Finset.sum_singleton]
  simp only [Finset.sum_insert hLM, Finset.sum_insert hMR,
    Finset.sum_insert hLM', Finset.sum_insert hMR', Finset.sum_insert hRz, Finset.sum_singleton,
    b.wL, b.wM, b.wR, b.before a ha, b.after z hz, Nat.cast_one, one_div]
  exact ⟨by ring, by ring, by ring⟩

#print axioms OnlySkips.residue
#print axioms OnlySkips.bounds
#print axioms block_sites
#print axioms BlockSites.listening
#print axioms BlockSites.mobilities

end HK.Wire.Plan
