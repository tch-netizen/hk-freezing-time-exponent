import Challenge
import LaunchStart
import PlanGeometry
import StrictTail
import PlanClip
import PadStep
import LowerEnd

/-! Invariants of the current time and the interval since the most
recent switch. The index r counts contacts on one half. -/
namespace HK.Wire.Plan

variable {N k r u t : ℕ} {hN : N+1 = middle k}

structure History (hN : N+1 = middle k) (r u t : ℕ) : Prop where
  rank : r < k
  spent : (r-1)*k^2 ≤ u
  start : Launch hN r u
  ordered : Monotone fun i => min (leftPressure hN u 0 i - (q:ℝ)) 0
  above : ∀ i : Fin (N+1), 8+2*pads k+4*r ≤ i.val → (q:ℝ) < leftPressure hN u 0 i
  earlier : ∀ j, j < r → contact k j u
  current : ∀ j, j < r → contact k j (u+t)
  interval : Stable k u t
  graph : stiffness (weights k) 1 (state k (u+t)) = stiffness (weights k) 1 (state k u) ∧
    mobility (weights k) 1 (state k (u+t)) = mobility (weights k) 1 (state k u)
  geometry : UnitGeometry (state k (u+t))
  skips : OnlySkips k r (state k (u+t))
  lower : Lower hN (u+t)
  upper : Upper k (u+t)

theorem stable_zero (k u : ℕ) : Stable k u 0 :=
  ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem history_start (hk : 0 < k) (hN : N+1 = middle k) : History hN 0 0 0 := by
  have h := launch_start hk hN
  exact ⟨hk, by simp, h, start_order hk hN, by simpa using start_strict hk hN,
    by simp, by simp, stable_zero k 0, ⟨rfl,rfl⟩, h.geometry, h.skips,
    lower_initial hk hN, upper_initial hk⟩

theorem has_pair (hN : N+1 = middle k) (hr : r < k) :
    ∃ f g : Fin (N+1), f.val = 7+2*pads k+4*r ∧ g.val = f.val+1 := by
  have hm : middle k = 8+2*pads k+4*k := rfl
  exact ⟨⟨7+2*pads k+4*r,by omega⟩,⟨8+2*pads k+4*r,by omega⟩,rfl,by simp; omega⟩

theorem Launch.strict (h : Launch hN r u) (hr : r < k)
    (ha : ∀ i : Fin (N+1), 8+2*pads k+4*r ≤ i.val → (q:ℝ) < leftPressure hN u 0 i)
    (hs : Stable k u t) (i : Fin (N+1)) (hi : 8+2*pads k+4*r ≤ i.val) :
    (q:ℝ) < leftPressure hN u t i := by
  obtain ⟨f,g,hf,hg⟩ := has_pair hN hr
  exact strict_stage (Nat.zero_lt_of_lt hr) hr h.geometry h.skips hN hs f g hf hg
    (fun j hj => ha j (by omega)) i (by omega)

namespace History

theorem pull (h : History hN r u t) (s : ℕ) :
    leftPressure hN u (t+s) = leftPressure hN (u+t) s := by
  funext i
  rw [leftPressure, leftPressure, oldPressure, oldPressure, predicted, predicted, h.graph.1]
  have he : evolve (weights k) 1 (state k u) (t+s) =
      evolve (weights k) 1 (state k (u+t)) s := by
    rw [restart_state,restart_state,Nat.add_assoc]
  erw [he]

theorem now (h : History hN r u t) : leftPressure hN u t = leftPressure hN (u+t) 0 :=
  h.pull 0

theorem weight (h : History hN r u t) : leftWeight hN u = leftWeight hN (u+t) := by
  funext i
  rw [leftWeight,leftWeight,wireWeight,wireWeight,h.graph.1]

theorem tail (h : History hN r u t) (i : Fin (N+1)) (hi : anchor k ≤ i.val) :
    (q:ℝ) ≤ leftPressure hN (u+t) 0 i := by
  have hr := h.rank
  rw [anchor_eq] at hi
  rw [← h.now]
  exact (h.start.strict hr h.above h.interval i (by omega)).le

theorem through (h : History hN r u t) : Stable k u (t+1) := by
  constructor
  · intro s hs
    rcases (Nat.le_of_lt_succ hs).eq_or_lt with rfl|hh
    · exact h.graph
    · exact h.interval.fixed s hh
  · intro s hs
    rcases (Nat.le_of_lt_succ hs).eq_or_lt with rfl|hh
    · exact h.lower.floor (Nat.zero_lt_of_lt h.rank) h.rank h.geometry h.skips h.tail
    · exact h.interval.lower s hh

theorem tentative (h : History hN r u t) (i : Fin (N+1)) :
    floorPressure k ≤ leftPressure hN (u+t) 1 i :=
  h.lower.tentative (Nat.zero_lt_of_lt h.rank) h.rank h.geometry h.skips h.tail _

theorem next_upper (h : History hN r u t) : Upper k (u+t+1) := by
  have hk := Nat.zero_lt_of_lt h.rank
  have hd := left_data hk h.rank.le h.start.geometry h.start.skips hN
  have he := (hd.budget hk h.through).trans h.start.budget
  rw [h.weight, h.pull] at he
  exact h.upper.step hk h.rank.le h.geometry h.skips
    (h.lower.speed hk h.rank h.geometry h.skips) he

theorem inputs (h : History hN r u t)
    (hc : ∀ i, leftPressure hN (u+t) 1 i ≤ (q:ℝ)+3/5) :
    GeometryInput hN r (u+t) := by
  have hk := Nat.zero_lt_of_lt h.rank
  refine ⟨h.rank,h.geometry,h.skips,h.tentative,hc,?_,?_⟩
  · exact Upper.edge hk h.rank.le h.geometry h.skips h.next_upper
      (h.lower.tentative hk h.rank h.geometry h.skips h.tail _) hN
  · rw [← h.pull]
    exact h.start.strict h.rank h.above h.through

theorem next_lower (h : History hN r u t) (hg : GeometryInput hN r (u+t)) :
    Lower hN (u+t+1) :=
  h.lower.advance (Nat.zero_lt_of_lt h.rank) h.rank h.geometry h.skips h.tail hg.next.1 hg.keep

theorem ordinary (h : History hN r u t) (hg : GeometryInput hN r (u+t))
    (hn : ¬contact k r (u+t+1)) : History hN r u (t+1) := by
  have he := hg.same h.current hn
  exact ⟨h.rank,h.spent,h.start,h.ordered,h.above,h.earlier,
    fun j hj => hg.retain j hj (h.current j hj),h.through,
    ⟨he.1.trans h.graph.1,he.2.trans h.graph.2⟩,hg.next.1,hg.unchanged hn,
    h.next_lower hg,h.next_upper⟩

theorem moving (h : History hN r u t) : state k (u+t+1) ≠ state k (u+t) :=
  move_from_pressure (Nat.zero_lt_of_lt h.rank)
    (h.lower.moving (Nat.zero_lt_of_lt h.rank) h.rank h.geometry h.skips)

end History

#print axioms stable_zero
#print axioms history_start
#print axioms has_pair
#print axioms Launch.strict
#print axioms History.pull
#print axioms History.now
#print axioms History.weight
#print axioms History.tail
#print axioms History.through
#print axioms History.tentative
#print axioms History.next_upper
#print axioms History.inputs
#print axioms History.next_lower
#print axioms History.ordinary
#print axioms History.moving

end HK.Wire.Plan
