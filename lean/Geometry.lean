import Challenge
import Weighted
import Mathlib.Tactic.Linarith

/-! A local test for the listening graph at radius one. It applies to
one profile at a time, including a tentative profile after an update. -/

namespace HK.Wire

variable {n : ℕ}

/-- In each row of four consecutive sites, at most one of the two
overlapping two-gap spans may be at most one. -/
structure UnitGeometry (x : Fin (n+1) → ℝ) : Prop where
  adjacent : ∀ t : Fin n, 0 < x t.succ - x t.castSucc ∧ x t.succ - x t.castSucc ≤ 1
  separated : ∀ i j k l : Fin (n+1), j.val = i.val+1 → k.val = i.val+2 →
    l.val = i.val+3 → x k - x i ≤ 1 → 1 < x l - x j

namespace UnitGeometry

variable {x : Fin (n+1) → ℝ}

/-- Allowed starts are indexed by the left site. A designated pair
may be either open or closed at the tested profile. -/
theorem of_template (allowed : ℕ → Prop)
    (hadj : ∀ t : Fin n, 0 < x t.succ - x t.castSucc ∧ x t.succ - x t.castSucc ≤ 1)
    (hsep : ∀ t : ℕ, t+2 < n → allowed t → ¬ allowed (t+1))
    (hother : ∀ i j : Fin (n+1), j.val = i.val+2 → ¬ allowed i.val → 1 < x j - x i) :
    UnitGeometry x := by
  refine ⟨hadj, ?_⟩
  intro i j k l hj hk hl hshort
  have hi : allowed i.val := by
    by_contra hn
    exact (hother i k hk hn).not_le hshort
  apply hother j l (by omega)
  rw [hj]
  exact hsep i.val (by omega) hi

#print axioms of_template

/-- Version using a vector of actual gap lengths. The two-gap lower
bound is required only outside the permitted starts. -/
theorem of_gap_template (allowed : ℕ → Prop) (g : Fin n → ℝ)
    (he : ∀ t : Fin n, x t.succ - x t.castSucc = g t)
    (hg : ∀ t, 0 < g t ∧ g t ≤ 1)
    (hsep : ∀ t : ℕ, t+2 < n → allowed t → ¬ allowed (t+1))
    (hother : ∀ a b : Fin n, b.val = a.val+1 → ¬ allowed a.val → 1 < g a + g b) :
    UnitGeometry x := by
  apply of_template allowed (fun t => by rw [he]; exact hg t) hsep
  intro i j hj hi
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val+1, by omega⟩
  have ha : a.castSucc = i := Fin.ext rfl
  have hb : b.succ = j := Fin.ext hj.symm
  have hab : a.succ = b.castSucc := Fin.ext rfl
  have h₁ := he a
  have h₂ := he b
  rw [ha, hab] at h₁
  rw [hb] at h₂
  linarith only [h₁, h₂, hother a b rfl hi]

#print axioms of_gap_template

theorem strictMono (h : UnitGeometry x) : StrictMono x := by
  intro i j
  induction j using Fin.induction with
  | zero => exact fun hij => False.elim (Nat.not_lt_zero i.val hij)
  | succ t ih =>
    intro hij
    have hlt := sub_pos.mp (h.adjacent t).1
    have hle : i ≤ t.castSucc := Nat.le_of_lt_succ hij
    rcases hle.eq_or_lt with he | hi
    · exact he.symm ▸ hlt
    · exact (ih hi).trans hlt

#print axioms strictMono

theorem near (h : UnitGeometry x) (t : Fin n) : t.succ ∈ heard 1 x t.castSucc := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (abs_of_pos (h.adjacent t).1).le.trans (h.adjacent t).2⟩

#print axioms near

/-- Three or more consecutive gaps always span more than the radius. -/
theorem three (h : UnitGeometry x) (i j : Fin (n+1)) (hj : i.val+3 ≤ j.val) :
    1 < x j - x i := by
  let a : Fin (n+1) := ⟨i.val+1, by omega⟩
  let b : Fin (n+1) := ⟨i.val+2, by omega⟩
  let c : Fin (n+1) := ⟨i.val+3, by omega⟩
  have ha := h.strictMono.monotone (show i ≤ a from Nat.le_succ _)
  have hb := h.strictMono.monotone (show b ≤ j from Nat.le_trans (Nat.le_succ _) hj)
  have hc := h.strictMono.monotone (show c ≤ j from hj)
  by_contra! hbad
  have hs : x b - x i ≤ 1 := by linarith only [hbad, hb]
  linarith only [hbad, ha, hc, h.separated i a b c rfl rfl rfl hs]

#print axioms three

theorem far (h : UnitGeometry x) (i j : Fin (n+1)) (hj : j ∈ heard 1 x i) :
    j.val ≤ i.val+2 := by
  by_contra! hbad
  exact (h.three i j hbad).not_le ((le_abs_self _).trans (Finset.mem_filter.mp hj).2)

#print axioms far

/-- Every self-loop and consecutive link is present. Two-step links
are decided by the current opinions, including equality at one. -/
theorem heard_iff (h : UnitGeometry x) (i j : Fin (n+1)) :
    j ∈ heard 1 x i ↔ (j.val ≤ i.val+1 ∧ i.val ≤ j.val+1) ∨
      ((j.val = i.val+2 ∨ i.val = j.val+2) ∧ |x j - x i| ≤ 1) := by
  have one (a b : Fin (n+1)) (hab : b.val ≤ a.val+1) : x b - x a ≤ 1 := by
    rcases le_or_gt b.val a.val with hle | hgt
    · exact (sub_nonpos.mpr (h.strictMono.monotone hle)).trans zero_le_one
    · let t : Fin n := ⟨a.val, by omega⟩
      have ha : t.castSucc = a := Fin.ext rfl
      have hb : t.succ = b := Fin.ext (show a.val+1 = b.val by omega)
      rw [← ha, ← hb]
      exact (h.adjacent t).2
  constructor
  · intro hj
    have hrow := (Finset.mem_filter.mp hj).2
    have hrev : i ∈ heard 1 x j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (abs_sub_comm _ _).le.trans hrow⟩
    have hj' := h.far i j hj
    have hi' := h.far j i hrev
    by_cases hs : j.val ≤ i.val+1 ∧ i.val ≤ j.val+1
    · exact Or.inl hs
    · exact Or.inr ⟨by omega, hrow⟩
  · intro hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hj with ⟨hji, hij⟩ | ⟨_, hd⟩
    · exact abs_sub_le_iff.mpr ⟨one i j hji, one j i hij⟩
    · exact hd

#print axioms heard_iff

theorem heard_eq (h : UnitGeometry x) (i : Fin (n+1)) :
    heard 1 x i = Finset.univ.filter (fun j : Fin (n+1) =>
      (j.val ≤ i.val+1 ∧ i.val ≤ j.val+1) ∨
      ((j.val = i.val+2 ∨ i.val = j.val+2) ∧ |x j - x i| ≤ 1)) := by
  ext j
  rw [h.heard_iff, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

#print axioms heard_eq

end UnitGeometry
end HK.Wire
