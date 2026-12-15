import Challenge
import Front
import Exponent

/-! Reflecting every opinion preserves neighborhoods and exchanges the
leftmost active opinion with the rightmost one. -/

namespace HK

variable {n : ℕ}

theorem reflect_neighbors (R : ℝ) (x : Profile n) (a : Fin n) :
    neighbors R (-x) a = neighbors R x a := by
  ext j
  rw [mem_iff, mem_iff]
  simp only [Pi.neg_apply, neg_sub_neg, and_comm]

theorem reflect_step (R : ℝ) (x : Profile n) :
    step R (-x) = -step R x := by
  funext i
  simp only [step, reflect_neighbors, Pi.neg_apply, Finset.sum_neg_distrib, neg_div]

theorem reflect_trajectory (R : ℝ) (x : Profile n) (t : ℕ) :
    trajectory R (-x) t = -trajectory R x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [trajectory, trajectory, ih, reflect_step]

theorem reflect_first {R : ℝ} {x : Profile n} {T : ℕ} (h : FirstFreeze R x T) :
    FirstFreeze R (-x) T := by
  simpa only [FirstFreeze, FrozenAt, reflect_trajectory, neg_inj] using h

theorem reflect_front (R : ℝ) (x : Profile n) (a : Fin n) :
    Front R (-x) a ↔ (Active R x a ∧ ∀ j, Active R x j → x j ≤ x a) := by
  simp only [Front, Active, reflect_neighbors, Pi.neg_apply, ne_eq, neg_inj,
    neg_le_neg_iff]

theorem reflect_mass (x : Profile n) (a : Fin n) :
    mass (-x) a = mass x a := by
  simp only [mass, Pi.neg_apply, neg_inj]

#print axioms reflect_neighbors
#print axioms reflect_step
#print axioms reflect_trajectory
#print axioms reflect_first
#print axioms reflect_front
#print axioms reflect_mass

end HK
