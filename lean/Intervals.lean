import Challenge
import Blocks
import PlanMix
import PlanReset

/-! Intervals are indexed by their initial time and number of updates.
The tentative final state is never required to have the old graph. -/
namespace HK.Wire.Plan

variable {N k r u t : ℕ} {hN : N+1 = middle k}

theorem left_data (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (hN : N+1 = middle k) : LeftData hN u :=
  ⟨hx, block_equal hk hr hx hs, block_closed hk hr hx hs hN,
    mix_plan hk hr hx hs hN (classify_full hk hr hx hs) (classify_half hk hr hx hs hN)⟩

theorem LeftData.budget (hk : 0 < k) (h : LeftData hN u) (hs : Stable k u t) :
    excess (q:ℝ) (leftWeight hN u) (leftPressure hN u t) ≤
      excess (q:ℝ) (leftWeight hN u) (leftPressure hN u 0) := by
  have hstep := h.step hk hs
  clear hs
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    exact (excess_nonincreasing h.mixing.positive (half_row_sum _ _ _)
      (fun i => wireWeight_pos (weights_pos hk) h.geometry _) (h.invariant hk)
      (hstep t (by omega))).trans (ih (fun s hst => hstep s (by omega)))

theorem first_budget (hk : 0 < k) (h : LeftData hN 0) (hs : Stable k 0 t) :
    excess (q:ℝ) (leftWeight hN 0) (leftPressure hN 0 t) ≤ 1/(50*(q:ℝ)) := by
  refine (h.budget hk hs).trans ?_
  have he : leftPressure hN 0 0 = fun i => stress (weights k) 1 (initial k)
      (halfGap (half_length hN) i) := funext fun i => pressure_zero k 0 _
  rw [he]
  exact initial_excess hk (half_length hN) _ _ h.mixing.upper

theorem first_cap (hk : 0 < k) (h : LeftData hN 0) (hs : Stable k 0 t) :
    ∀ i, leftPressure hN 0 t i ≤ (q:ℝ)+3/50 := by
  have hstep := h.step hk hs
  clear hs
  induction t with
  | zero =>
    intro i
    rw [leftPressure, pressure_zero]
    have hm : 10 ≤ (crowd k:ℝ) :=
      (by norm_num [q] : (10:ℝ) ≤ q).trans (Nat.cast_le.mpr (crowd_ge_q hk))
    refine (initial_stress_cap hk _).trans (add_le_add_left ?_ _)
    apply le_trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<100)
      (by nlinarith only [hm] : 100 ≤ (crowd k:ℝ)^2))
    norm_num
  | succ t ih =>
    intro i
    apply (hstep t (by omega) i).trans
    calc
      _ ≤ ∑ j, leftTransition hN 0 i j * ((q:ℝ)+3/50) := by
        apply Finset.sum_le_sum
        exact fun j _ => mul_le_mul_of_nonneg_left
          (ih (fun s hst => hstep s (by omega)) j) (h.mixing.positive i j)
      _ = _ := by rw [← Finset.sum_mul, leftTransition, half_row_sum, one_mul]

/-- Data at a stage start. A zero index means the initial state.
For positive indices the pulse comes from the preceding right gap. -/
structure Launch (hN : N+1 = middle k) (r u : ℕ) : Prop where
  geometry : UnitGeometry (state k u)
  skips : OnlySkips k r (state k u)
  first : r = 0 → u = 0
  budget : excess (q:ℝ) (leftWeight hN u) (leftPressure hN u 0) ≤ 2/(q:ℝ)
  signal : 0 < r → ∃ a : Fin (N+1), a.val+3 = 7+2*pads k+4*r ∧
    (q:ℝ)+1/2 ≤ leftPressure hN u 0 a ∧
    ∀ j, a ≤ j → (q:ℝ) < leftPressure hN u 0 j

theorem Launch.finish (hk : 2 ≤ k) (hr : r < k) (h : Launch hN r u)
    (hs : Stable k u t) (f g : Fin (N+1)) (hf : f.val = 7+2*pads k+4*r)
    (hclip : Monotone fun i => min (leftPressure hN u t i - (q:ℝ)) 0)
    (hpair : leftPressure hN u t f + leftPressure hN u t g ≤ 2*(q:ℝ))
    (hright : (q:ℝ) < leftPressure hN u t g) :
    (0 < r → q^170*k^2 < t) ∧
    excess (q:ℝ) (leftWeight hN u) (leftPressure hN u t) ≤ 1/(50*(q:ℝ)) ∧
    ∀ i, leftPressure hN u t i ≤ (q:ℝ)+3/50 := by
  have hk' : 0 < k := by omega
  have hd := left_data hk' hr.le h.geometry h.skips hN
  by_cases hz : r = 0
  · obtain rfl := h.first hz
    exact ⟨fun h => by omega, first_budget hk' hd hs, first_cap hk' hd hs⟩
  obtain ⟨a,ha,hp,hu⟩ := h.signal (by omega)
  let e := halfGap (half_length hN)
  have hw : WindowData k (weights k) (state k u) (e f) (e a) :=
    row_window hk hr hf (show f.val = a.val+3 by omega) h.geometry h.skips
      (classify_full hk' hr.le h.geometry h.skips)
  have hp' : (q:ℝ)+1/2 ≤ stress (weights k) 1 (state k u) (e a) := by
    rwa [leftPressure, pressure_zero] at hp
  have hu' (j : Fin (2*middle k)) (hj : (e a).val ≤ j.val) (hj' : j.val ≤ f.val+2) :
      (q:ℝ) < stress (weights k) 1 (state k u) j := by
    have hlen : middle k = 8+2*pads k+4*k := rfl
    let b : Fin (N+1) := ⟨j.val,by omega⟩
    have hh := hu b (show a.val ≤ j.val from hj)
    rw [leftPressure, pressure_zero, show halfGap (half_length hN) b = j from Fin.ext rfl] at hh
    exact hh
  obtain ⟨hw',he⟩ := stage_end hk hd hs f g (e a) (by omega) hw hp' hu'
    h.budget hclip hpair hright
  exact ⟨fun _ => hw',he⟩

#print axioms left_data
#print axioms LeftData.budget
#print axioms first_budget
#print axioms first_cap
#print axioms Launch.finish

end HK.Wire.Plan
