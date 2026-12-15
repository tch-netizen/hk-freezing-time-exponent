import Challenge
import LowerWire
import PadStart

/-! The lower comparison forces the endpoint crowd to move. -/

namespace HK.Wire.Plan

variable {N k r u : ℕ} {hN : N+1 = middle k}

theorem endpoint_motion (hk : 0 < k) (hr : r ≤ k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u)) :
    state k (u+1) (point k 0) - state k u (point k 0) =
      pressure (weights k) 1 (state k u) 1 / ((crowd k:ℝ)*((crowd k:ℝ)+1)) := by
  have hv := pressure_velocity_div (weights_pos hk) zero_lt_one (state k u) (point k 0)
  have hz : point k 0 = (0 : Fin (2*middle k+1)) := Fin.ext (point_val (Nat.zero_le _))
  rw [point_val (Nat.zero_le _), zero_add] at hv
  erw [(pressure_ends (weights k) 1 (state k u)).1, sub_zero, div_eq_mul_inv] at hv
  change state k (u+1) (point k 0) - state k u (point k 0) =
    pressure (weights k) 1 (state k u) 1 * mobility (weights k) 1 (state k u) (point k 0) at hv
  rw [hv, hz, mobility_endpoint hr hx hs, one_div, div_eq_mul_inv]

theorem Lower.first (h : Lower hN u) (hk : 0 < k) (hr : r < k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u)) :
    floorPressure k ≤ pressure (weights k) 1 (state k u) 1 := by
  let a := halfGap (half_length hN) 0
  have ha : (0 : Fin (N+1)).val < anchor k := by rw [anchor_eq, Fin.val_zero]; omega
  have hh := (lowerProfile_floor hk hr.le hx hs a).trans (h 0 ha)
  rw [leftPressure,pressure_zero] at hh
  exact hh

theorem Lower.speed (h : Lower hN u) (hk : 0 < k) (hr : r < k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u)) :
    Plan.speed k ≤ state k (u+1) (point k 0) - state k u (point k 0) := by
  have hm : (q:ℝ)+1 ≤ crowd k := by
    have he : 1 ≤ (q:ℝ) := by norm_num [q]
    linarith only [large_crowd hk, he]
  rw [endpoint_motion hk hr.le hx hs]
  have hf := h.first hk hr hx hs
  exact (endpoint_floor q_real hm hf hf).2

theorem Lower.moving (h : Lower hN u) (hk : 0 < k) (hr : r < k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u)) :
    0 < pressure (weights k) 1 (state k u) 1 := by
  have hm := crowd_pos hk
  have hq := q_real
  have hv := h.speed hk hr hx hs
  rw [endpoint_motion hk hr.le hx hs, div_eq_mul_inv] at hv
  have hp : 0 < Plan.speed k := by unfold Plan.speed; positivity
  exact pos_of_mul_pos_left (hp.trans_le hv) (by positivity)

#print axioms endpoint_motion
#print axioms Lower.first
#print axioms Lower.speed
#print axioms Lower.moving

end HK.Wire.Plan
