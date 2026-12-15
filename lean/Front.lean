import Challenge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HK

variable {n : ℕ} {R : ℝ} {x : Profile n}

/-- A label with a neighbour at a different opinion. -/
def Active (R : ℝ) (x : Profile n) (i : Fin n) : Prop :=
  ∃ j ∈ neighbors R x i, x j ≠ x i

/-- Any label minimizing the opinion among active labels. -/
def Front (R : ℝ) (x : Profile n) (a : Fin n) : Prop :=
  Active R x a ∧ ∀ j : Fin n, Active R x j → x a ≤ x j

/-- Count all labels at exactly the specified opinion. -/
noncomputable def mass (x : Profile n) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun j => x j = x a).card

theorem self_mem (hR : 0 < R) (x : Profile n) (i : Fin n) :
    i ∈ neighbors R x i := by simp [neighbors, hR.le]

theorem degree_pos (hR : 0 < R) (x : Profile n) (i : Fin n) :
    0 < ((neighbors R x i).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, self_mem hR x i⟩)

theorem mem_iff (x : Profile n) (i j : Fin n) :
    j ∈ neighbors R x i ↔ x j - x i ≤ R ∧ x i - x j ≤ R := by
  simp [neighbors, abs_sub_le_iff]

theorem inactive_step {i : Fin n} (hR : 0 < R) (hi : ¬ Active R x i) :
    step R x i = x i := by
  rw [step, div_eq_iff (degree_pos hR x i).ne', mul_comm,
    ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun j hj => by_contra fun h => hi ⟨j, hj, h⟩

theorem has_front (hR : 0 < R) (h : step R x ≠ x) :
    ∃ i, Front R x i := by
  classical
  have hex : ∃ i, Active R x i := by
    by_contra! hall
    exact h (funext fun i => inactive_step hR (hall i))
  obtain ⟨i, hi⟩ := hex
  obtain ⟨a, ha, hm⟩ := Finset.exists_min_image
    (Finset.univ.filter (Active R x)) x ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  exact ⟨a, (Finset.mem_filter.mp ha).2, fun j hj =>
    hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩

theorem front_le {a : Fin n} (ha : Front R x a) (j : Fin n)
    (hj : j ∈ neighbors R x a) : x a ≤ x j := by
  by_contra! h
  exact h.not_le (ha.2 j ⟨a, (mem_iff _ _ _).mpr ((mem_iff _ _ _).mp hj).symm, h.ne'⟩)

#print axioms self_mem
#print axioms degree_pos
#print axioms mem_iff
#print axioms inactive_step
#print axioms has_front
#print axioms front_le

end HK
