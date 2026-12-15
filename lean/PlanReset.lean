import Challenge
import Stage
import Layout

/-! A contact changes the stiffness used to evaluate a single state.
The two changed rows each gain the two-gap span. The change in the
reciprocal row weights is computed using exactly the same row identity. -/

noncomputable section
namespace HK.Wire.Plan

variable {N k u t : ℕ} {hN : N+1 = middle k} {f g : Fin (N+1)}

def leftGap (hN : N+1 = middle k) (v : ℕ) (i : Fin (N+1)) : ℝ :=
  gaps (state k v) (halfGap (half_length hN) i)

/-- Full stiffness rows at indices in the left half. Updates strictly on
the right half are allowed, because those rows are never used here. -/
structure SwitchRows (hN : N+1 = middle k) (u t : ℕ) (f g : Fin (N+1)) : Prop where
  next : g.val = f.val+1
  before : ∀ i, i = f ∨ i = g → ∀ j,
    stiffness (weights k) 1 (state k u) (halfGap (half_length hN) i) j =
      if j = halfGap (half_length hN) i then (c:ℝ) else 0
  delta : ∀ i j,
    stiffness (weights k) 1 (state k (u+t)) (halfGap (half_length hN) i) j =
      stiffness (weights k) 1 (state k u) (halfGap (half_length hN) i) j +
        if i = f ∨ i = g then
          (if j = halfGap (half_length hN) f then 1 else 0) +
          (if j = halfGap (half_length hN) g then 1 else 0)
        else 0

/-- Constructor from the explicit activated pair and unchanged rows. -/
theorem SwitchRows.of_pair
    (hold : ∀ i, i = f ∨ i = g → ∀ j,
      stiffness (weights k) 1 (state k u) (halfGap (half_length hN) i) j =
        if j = halfGap (half_length hN) i then (c:ℝ) else 0)
    (hpair : PairRows (stiffness (weights k) 1 (state k (u+t)))
      (mobility (weights k) 1 (state k (u+t)))
      (halfGap (half_length hN) f) (halfGap (half_length hN) g))
    (hrest : ∀ i, i ≠ f → i ≠ g → ∀ j,
      stiffness (weights k) 1 (state k (u+t)) (halfGap (half_length hN) i) j =
      stiffness (weights k) 1 (state k u) (halfGap (half_length hN) i) j) :
    SwitchRows hN u t f g := by
  have hne : halfGap (half_length hN) f ≠ halfGap (half_length hN) g := by
    have := hpair.next
    omega
  refine ⟨hpair.next, hold, ?_⟩
  intro i j
  by_cases hi : i = f ∨ i = g
  · rw [if_pos hi, hold i hi]
    rcases hi with rfl | rfl
    · rw [hpair.left]
      split_ifs <;> first | omega | ring
    · rw [hpair.right]
      split_ifs <;> first | omega | ring
  · rw [if_neg hi, add_zero]
    exact hrest i (fun h => hi (.inl h)) (fun h => hi (.inr h)) j

theorem floor_close (hk : 0 < k) : (q:ℝ)-1/10 ≤ floorPressure k := by
  have hbig : 5*q^2 ≤ crowd k :=
    (show 5*q^2 ≤ crowdScale by decide).trans (Nat.le_mul_of_pos_right _ hk)
  have hbig' : 5*(q:ℝ)^2 ≤ crowd k := by exact_mod_cast hbig
  have hm : 0 < (crowd k:ℝ) := Nat.cast_pos.mpr
    (lt_of_lt_of_le (by decide : 0 < q) (crowd_ge_q hk))
  exact sub_le_sub_left ((div_le_iff₀ hm).mpr (by linarith only [hbig'])) _

namespace SwitchRows

private theorem before_sum (h : SwitchRows hN u t f g)
    (y : Fin (2*middle k) → ℝ) (i : Fin (N+1)) (hi : i = f ∨ i = g) :
    (∑ j, stiffness (weights k) 1 (state k u) (halfGap (half_length hN) i) j * y j) =
      (c:ℝ) * y (halfGap (half_length hN) i) := by
  simp only [h.before i hi, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem update_sum (h : SwitchRows hN u t f g)
    (y : Fin (2*middle k) → ℝ) (i : Fin (N+1)) :
    (∑ j, stiffness (weights k) 1 (state k (u+t)) (halfGap (half_length hN) i) j * y j) =
      (∑ j, stiffness (weights k) 1 (state k u) (halfGap (half_length hN) i) j * y j) +
      if i = f ∨ i = g then y (halfGap (half_length hN) f) + y (halfGap (half_length hN) g)
        else 0 := by
  by_cases hi : i = f ∨ i = g
  · simp only [h.delta i, if_pos hi, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simp only [h.delta i, if_neg hi, add_zero]

/-- The old graph still evaluates the two ordinary pressures at the
terminal opinions, whether or not that graph persists until this time. -/
theorem before_pressure (h : SwitchRows hN u t f g)
    (i : Fin (N+1)) (hi : i = f ∨ i = g) :
    leftPressure hN u t i = 2*(q:ℝ)*leftGap hN (u+t) i := by
  rw [leftPressure, oldPressure, predicted, restart_state, h.before_sum _ _ hi,
    show (c:ℝ) = 2*(q:ℝ) by norm_num [c, q]]
  rfl

theorem pressure (h : SwitchRows hN u t f g) (i : Fin (N+1)) :
    leftPressure hN (u+t) 0 i = leftPressure hN u t i +
      if i = f ∨ i = g then leftGap hN (u+t) f + leftGap hN (u+t) g else 0 := by
  unfold leftPressure oldPressure predicted
  rw [restart_state k u t]
  exact h.update_sum _ _

theorem weights_pair (h : SwitchRows hN u t f g) (i : Fin (N+1)) (hi : i = f ∨ i = g) :
    leftWeight hN u i = 1/(2*(q:ℝ)) ∧ leftWeight hN (u+t) i = 1/(2*(q:ℝ)+2) := by
  have hb := h.before_sum (fun _ => 1) i hi
  have ha := h.update_sum (fun _ => 1) i
  simp only [mul_one] at hb
  simp only [mul_one, hb, if_pos hi] at ha
  unfold leftWeight wireWeight
  rw [hb, ha, one_div, one_div, show (c:ℝ) = 2*(q:ℝ) by norm_num [c, q]]
  norm_num

theorem weight_same (h : SwitchRows hN u t f g) (i : Fin (N+1)) (hf : i ≠ f) (hg : i ≠ g) :
    leftWeight hN (u+t) i = leftWeight hN u i := by
  have ha := h.update_sum (fun _ => 1) i
  simp only [mul_one, if_neg (not_or.mpr ⟨hf,hg⟩), add_zero] at ha
  exact congrArg Inv.inv ha


/-- Both switched gaps receive a fresh positive pulse, using only the
two local tentative lower bounds. -/
theorem gain (h : SwitchRows hN u t f g) (hk : 0 < k)
    (hf : floorPressure k ≤ leftPressure hN u t f)
    (hg : floorPressure k ≤ leftPressure hN u t g) :
    (q:ℝ)+1/2 ≤ leftPressure hN (u+t) 0 f ∧
    (q:ℝ)+1/2 ≤ leftPressure hN (u+t) 0 g := by
  rw [h.pressure f, h.pressure g, if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
  exact activation_lift (by norm_num [q] : 100 ≤ (q:ℝ))
    (h.before_pressure f (.inl rfl)) (h.before_pressure g (.inr rfl))
    ((floor_close hk).trans hf) ((floor_close hk).trans hg)

/-- The two changed weights are both smaller than before. The new loading
uses the same reciprocal stiffness row sums as the mixing estimate. -/
theorem reset (h : SwitchRows hN u t f g) (hk : 0 < k)
    (hx : UnitGeometry (state k u))
    (hspan : leftGap hN (u+t) f + leftGap hN (u+t) g ≤ 1)
    (he : excess (q:ℝ) (leftWeight hN u) (leftPressure hN u t) ≤ 1/(50*(q:ℝ))) :
    excess (q:ℝ) (leftWeight hN (u+t)) (leftPressure hN (u+t) 0) ≤ 2/(q:ℝ) := by
  have hq : 0 < (q:ℝ) := by norm_num [q]
  refine reset_switch hq f g ?_ ?_ (h.weights_pair f (.inl rfl)).2.le
    (h.weights_pair g (.inr rfl)).2.le ?_ ?_ ?_ he
  · intro i
    by_cases hi : i = f ∨ i = g
    · rw [(h.weights_pair i hi).2]
      positivity
    · rw [h.weight_same i (not_or.mp hi).1 (not_or.mp hi).2]
      exact wireWeight_pos (weights_pos hk) hx _
  · intro i
    by_cases hi : i = f ∨ i = g
    · rw [(h.weights_pair i hi).2, (h.weights_pair i hi).1]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · exact (h.weight_same i (not_or.mp hi).1 (not_or.mp hi).2).le
  · rw [h.pressure f, if_pos (Or.inl rfl)]
    exact add_le_add le_rfl hspan
  · rw [h.pressure g, if_pos (Or.inr rfl)]
    exact add_le_add le_rfl hspan
  · intro i hf hg
    rw [h.pressure i, if_neg (not_or.mpr ⟨hf,hg⟩), add_zero]

/-- The reset preserves the floor and gives the stronger cap outside the
two switched rows. -/
theorem bounds (h : SwitchRows hN u t f g) (hk : 0 < k)
    (hspan : leftGap hN (u+t) f + leftGap hN (u+t) g ≤ 1)
    (hlo : ∀ i, floorPressure k ≤ leftPressure hN u t i)
    (hhi : ∀ i, leftPressure hN u t i ≤ (q:ℝ)+3/50) (i : Fin (N+1)) :
    floorPressure k ≤ leftPressure hN (u+t) 0 i ∧
    leftPressure hN (u+t) 0 i ≤ (q:ℝ)+3/50 + if i = f ∨ i = g then 1 else 0 := by
  constructor
  · by_cases hi : i = f ∨ i = g
    · have gain := h.gain hk (hlo f) (hlo g)
      have hq : floorPressure k ≤ (q:ℝ)+1/2 :=
        (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity))
      rcases hi with rfl | rfl
      · exact hq.trans gain.1
      · exact hq.trans gain.2
    · rw [h.pressure i, if_neg hi, add_zero]
      exact hlo i
  · rw [h.pressure i]
    exact add_le_add (hhi i) (by split <;> first | exact hspan | exact le_rfl)

/-- The strict suffix extends to the first newly active gap and the
order of clipped pressures survives the contact. -/
theorem ordered (h : SwitchRows hN u t f g) (hk : 0 < k)
    (hf : floorPressure k ≤ leftPressure hN u t f)
    (hg : floorPressure k ≤ leftPressure hN u t g)
    (hclip : Monotone fun i => min (leftPressure hN u t i - (q:ℝ)) 0)
    (hsuffix : ∀ i, g < i → (q:ℝ) < leftPressure hN u t i) :
    (∀ i, f ≤ i → (q:ℝ) < leftPressure hN (u+t) 0 i) ∧
    Monotone fun i => min (leftPressure hN (u+t) 0 i - (q:ℝ)) 0 := by
  obtain ⟨hp, hp'⟩ := h.gain hk hf hg
  have hfg := h.next
  have hs (i : Fin (N+1)) (hi : f ≤ i) : (q:ℝ) < leftPressure hN (u+t) 0 i := by
    by_cases he : i = f ∨ i = g
    · rcases he with rfl | rfl
      · linarith only [hp]
      · linarith only [hp']
    · rw [h.pressure i, if_neg he, add_zero]
      exact hsuffix i (by omega)
  refine ⟨hs, clipped_after_activation _ _ f hclip ?_ hs⟩
  intro i hi
  rw [h.pressure i, if_neg (by omega : ¬ (i = f ∨ i = g)), add_zero]

end SwitchRows

#print axioms SwitchRows.of_pair
#print axioms floor_close
#print axioms SwitchRows.before_pressure
#print axioms SwitchRows.pressure
#print axioms SwitchRows.weights_pair
#print axioms SwitchRows.weight_same
#print axioms SwitchRows.gain
#print axioms SwitchRows.reset
#print axioms SwitchRows.bounds
#print axioms SwitchRows.ordered

end HK.Wire.Plan
end
