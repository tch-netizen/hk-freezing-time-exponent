import Challenge
import Intervals
import PlanActivation

/-! The prescribed initial state starts the first stage. All statements
refer to the actual cut pressures of the weighted profile. -/

namespace HK.Wire.Plan

variable {k N : ℕ}

private theorem start_graph (hk : 0 < k) :
    UnitGeometry (state k 0) ∧ OnlySkips k 0 (state k 0) := by
  change UnitGeometry (initial k) ∧ OnlySkips k 0 (initial k)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [first_gap k i.castSucc i.succ rfl]
    exact gap_range hk _
  · intro a b z y _ hz _ h
    exact False.elim ((initial_separated hk a z hz.ge).not_le h)
  · intro a b hb hh
    have he := ((heard_initial hk a b).mp hh).1
    omega

private theorem start_value (hk : 0 < k) (hN : N+1 = middle k) (i : Fin (N+1)) :
    leftPressure hN 0 0 i =
      if i.val ≤ 1 then (q:ℝ)-1/(crowd k:ℝ) else (q:ℝ)+1/(crowd k:ℝ)^2 := by
  rw [leftPressure, pressure_zero]
  have he := initial_stress hk (halfGap (half_length hN) i)
  rw [show (halfGap (half_length hN) i).val = i.val from rfl,
    min_eq_left (show i.val ≤ 2*middle k-1-i.val by omega)] at he
  exact he

private theorem zero_interval (k : ℕ) : Stable k 0 0 :=
  ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem launch_start (hk : 0 < k) (hN : N+1 = middle k) : Launch hN 0 0 := by
  obtain ⟨hx, hs⟩ := start_graph hk
  have hd := left_data hk (Nat.zero_le k) hx hs hN
  refine ⟨hx,hs,fun _ => rfl,?_,fun h => False.elim (Nat.lt_irrefl _ h)⟩
  exact (first_budget hk hd (zero_interval k)).trans (by norm_num [q])

theorem start_order (hk : 0 < k) (hN : N+1 = middle k) :
    Monotone fun i => min (leftPressure hN 0 0 i - (q:ℝ)) 0 := by
  intro i j hij
  dsimp only
  apply min_le_min _ le_rfl
  apply sub_le_sub_right
  rw [start_value hk hN, start_value hk hN]
  split_ifs <;> first | exact le_rfl | omega |
    exact (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem start_strict (hk : 0 < k) (hN : N+1 = middle k) :
    ∀ i : Fin (N+1), 8+2*pads k ≤ i.val → (q:ℝ) < leftPressure hN 0 0 i := by
  intro i hi
  rw [start_value hk hN, if_neg (by omega)]
  have hm : 0 < (crowd k:ℝ) := Nat.cast_pos.mpr
    ((by decide : 0 < q).trans_le (crowd_ge_q hk))
  exact lt_add_of_pos_right _ (by positivity)

theorem start_cap (hk : 0 < k) (hN : N+1 = middle k) :
    ∀ i, leftPressure hN 0 0 i ≤ (q:ℝ)+3/5 := by
  intro i
  have h := launch_start hk hN
  have hd := left_data hk (Nat.zero_le k) h.geometry h.skips hN
  exact (first_cap hk hd (zero_interval k) i).trans
    (add_le_add le_rfl (by norm_num))

#print axioms launch_start
#print axioms start_order
#print axioms start_strict
#print axioms start_cap

end HK.Wire.Plan
