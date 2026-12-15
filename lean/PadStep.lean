import Challenge
import PadBound

/-! Advancing the cumulative upper comparison with the actual HK step. -/
noncomputable section
namespace HK.Wire.Plan

variable {k u r i N : ℕ} {hN : N+1 = middle k}

def inertia (k u i : ℕ) := unitInertia (weights k) (state k u) (point k i)
def advance (k u : ℕ) := state k (u+1) (point k 0) - state k u (point k 0)

theorem pad_mass (hi : i ≤ middle k) : weights k (point k i) = leftMass k i := by
  rw [weights, point_val (by omega : i ≤ 2 * middle k), min_eq_left (by omega)]

theorem inertia_lower (hk : 0 < k) (hx : UnitGeometry (state k u)) (hi : i < padEnd k) :
    link k i + link k (i+1) + (leftMass k (i+1):ℝ)^2 ≤ inertia k u (i+1) := by
  have h := pad_limit k
  have hp (a : ℕ) (ha : a ≤ i+2) := point_val (k := k) (i := a) (by omega)
  have hs := heard_three_lower (weights_pos hk) hx (point k i) (point k (i+1))
    (point k (i+2)) (by rw [hp _ (by omega), hp _ (by omega)])
    (by rw [hp _ (by omega), hp _ (by omega)])
  unfold inertia unitInertia
  have hg := mul_le_mul_of_nonneg_left hs
    (Nat.cast_nonneg (α := ℝ) (weights k (point k (i+1))))
  rw [pad_mass (by omega : i ≤ middle k), pad_mass (by omega : i+1 ≤ middle k),
    pad_mass (by omega : i+2 ≤ middle k)] at hg
  rw [pad_mass (by omega : i+1 ≤ middle k)]
  apply le_trans _ hg
  unfold link
  exact le_of_eq (by ring)

theorem inertia_first (hr : r ≤ k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) :
    inertia k u 1 = (crowd k:ℝ)+q+1 := by
  have h := pad_limit k
  unfold inertia unitInertia
  erw [heard_first hr hx hs _ (point_val (by omega : 1 ≤ 2*middle k)),
    pad_mass (by omega : 1 ≤ middle k)]
  simp [leftMass, add_right_comm]

theorem stretch_update (hk : 0 < k) (hi : i < padEnd k) :
    stretch k (u+1) i = stretch k u i +
      (padPull k u 0 (i+1)-padPull k u 0 i)/inertia k u (i+1) - advance k u := by
  have h := pad_limit k
  have hv := pressure_velocity_div (weights_pos hk) zero_lt_one (state k u) (point k (i+1))
  rw [point_val (by omega : i+1 ≤ 2*middle k)] at hv
  have hp (a : ℕ) (ha : a ≤ i+1) :
      padPull k u 0 a = pressure (weights k) 1 (state k u) (a+1) := by
    rw [padPull, pressure_zero, stress, cut_val (by omega : a < middle k)]
  rw [hp _ le_rfl, hp i (by omega)]
  have he : state k (u+1) (point k (i+1)) - state k u (point k (i+1)) =
      (pressure (weights k) 1 (state k u) (i+1+1) -
       pressure (weights k) 1 (state k u) (i+1))/inertia k u (i+1) := hv
  unfold stretch advance
  linarith only [he]

theorem speed_pos (hk : 0 < k) : 0 < speed k :=
  div_pos q_real (mul_pos (by norm_num) (pow_pos (crowd_pos hk) _))

theorem stretch_first (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (h : Upper k u) (hv : speed k ≤ advance k u) :
    stretch k (u+1) 0 ≤ ceiling k 0 := by
  have h1 : 1 ≤ padEnd k := by unfold padEnd; omega
  have hf := deviation_mul hk hr hx hs (by omega : 0 ≤ padEnd k) 0
  have hg := deviation_mul hk hr hx hs h1 0
  rw [Nat.add_zero, (link_first k).1, ← stretch_zero] at hf
  rw [Nat.add_zero, (link_first k).2, ← stretch_diff k u 0] at hg
  have hz := h 0 (by omega)
  have ht := h 1 h1
  rw [ceiling_zero] at hz ⊢
  rw [ceiling_one] at ht
  have hs' := stretch_update (u := u) hk (show 0 < padEnd k from h1)
  rw [inertia_first hr hx hs] at hs'
  have hb : 0 ≤ debt := by unfold debt; positivity
  exact (prefix_endpoint (crowd_pos hk) q_real hf hg hs' hz
    (ht.trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (by positivity)))
    ((speed_pos hk).le.trans hv)).2

theorem stretch_inside (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (h : Upper k u) (hv : speed k ≤ advance k u)
    (hi : 1 ≤ i) (hi' : i < padEnd k) : stretch k (u+1) i ≤ ceiling k i := by
  have hf := deviation_mul hk hr hx hs hi'.le 0
  have hg := deviation_mul hk hr hx hs (show i+1 ≤ padEnd k from hi') 0
  have hd := stretch_diff k u (i-1)
  rw [Nat.sub_add_cancel hi] at hd
  rw [Nat.add_zero, ← hd] at hf
  rw [Nat.add_zero, ← stretch_diff] at hg
  have hm := inertia_lower hk hx hi'
  have ha := link_pos hk i
  have hb := q_real.trans_le (link_lower hi')
  have hM : 0 < inertia k u (i+1) := lt_of_lt_of_le (by positivity) hm
  have hw : 0 ≤ inertia k u (i+1) - link k i - link k (i+1) := by
    linarith only [hm,sq_nonneg (leftMass k (i+1):ℝ)]
  have hc : curve i - curve (i-1) ≤ inertia k u (i+1) := by
    have hq : 1 ≤ (q:ℝ) := by norm_num [q]
    linarith only [curve_step hi hi',hm,ha,hq,link_lower hi']
  have hslope := ceiling_slope (show i-1 < padEnd k by omega)
  rw [Nat.sub_add_cancel hi] at hslope
  let V := speed k * (curve i - curve (i-1)) / inertia k u (i+1)
  have hv' : V ≤ advance k u := by
    apply le_trans _ hv
    exact (div_le_iff₀ hM).mpr (mul_le_mul_of_nonneg_left hc (speed_pos hk).le)
  have he : link k (i+1) * (ceiling k (i+1)-ceiling k i) -
      link k i * (ceiling k i-ceiling k (i-1)) = V * inertia k u (i+1) := by
    rw [ceiling_slope hi',hslope]
    unfold V
    rw [div_mul_cancel₀ _ hM.ne']
    ring
  exact prefix_upper ha.le hb.le hM hw hf hg (stretch_update hk hi') he
    (h _ (by omega)) (h _ hi'.le) (h _ hi') hv'

theorem Upper.step (h : Upper k u) (hk : 0 < k) (hr : r ≤ k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u))
    (hv : speed k ≤ advance k u)
    (he : excess (q:ℝ) (leftWeight hN u) (leftPressure hN u 1) ≤ 2/(q:ℝ)) :
    Upper k (u+1) := by
  intro i hi
  by_cases h0 : i = 0
  · subst i; exact stretch_first hk hr hx hs h hv
  rcases hi.eq_or_lt with h' | h'
  · subst i; exact pad_terminal hk hr hx hs he
  · exact stretch_inside hk hr hx hs h hv (by omega) h'

#print axioms pad_mass
#print axioms inertia_lower
#print axioms inertia_first
#print axioms stretch_update
#print axioms speed_pos
#print axioms stretch_first
#print axioms stretch_inside
#print axioms Upper.step

end HK.Wire.Plan
end
