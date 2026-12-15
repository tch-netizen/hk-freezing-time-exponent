import Challenge
import Clock
import WindowWait
import StageEnergy
import WireWeights
import Half

/-! Both comparisons on the same interval of the true trajectory. -/
noncomputable section
namespace HK.Wire.Plan

variable {N k u t : ℕ}

structure MixingData (P : Matrix (Fin (N+1)) (Fin (N+1)) ℝ)
    (W : Fin (N+1) → ℝ) : Prop where
  positive : ∀ i j, 0 ≤ P i j
  lower : ∀ i, i ≠ 0 → 1/(3*(q:ℝ)) ≤ W i
  upper : ∀ i, W i ≤ 1/(q:ℝ)
  endColumn : ∀ i, W 0 * P 0 i ≤ W i * (1/200)
  stay : ∀ i, i ≠ 0 → 1/(3*(q:ℝ)) ≤ P i i
  left : ∀ i j : Fin (N+1), i ≠ 0 → j.val = i.val+1 → 1/(8*(q:ℝ)) ≤ P j i

theorem MixingData.transition {P : Matrix (Fin (N+1)) (Fin (N+1)) ℝ}
    {W : Fin (N+1) → ℝ} (h : MixingData P W)
    (i j : Fin (N+1)) (hi : i ≠ 0) (hj : j.val = i.val+1) :
    1/(72*(q:ℝ)^3) ≤ W j * P j i * P i i := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by decide : 0 < q)
  have hj0 : j ≠ 0 := by
    intro he
    rw [he, Fin.val_zero] at hj
    omega
  have hw := h.lower j hj0
  have hw0 := (show 0 ≤ 1/(3*(q:ℝ)) by positivity).trans hw
  calc
    _ = (1/(3*(q:ℝ))) * (1/(8*(q:ℝ))) * (1/(3*(q:ℝ))) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul hw (h.left i j hi hj) (by positivity) hw0)
      (h.stay i hi) (by positivity) (mul_nonneg hw0 (h.positive j i))

def oldPressure (k u : ℕ) :=
  predicted (stiffness (weights k) 1 (state k u)) (weights k) 1 (state k u)

def leftPressure (hN : N+1 = middle k) (u s : ℕ) (i : Fin (N+1)) :=
  oldPressure k u s (halfGap (half_length hN) i)

def leftWeight (hN : N+1 = middle k) (u : ℕ) (i : Fin (N+1)) :=
  wireWeight (weights k) (state k u) (halfGap (half_length hN) i)

def leftTransition (hN : N+1 = middle k) (u : ℕ) :=
  halfOperator (half_length hN) (stiffness (weights k) 1 (state k u))
    (mobility (weights k) 1 (state k u))

theorem restart_state (k u s : ℕ) :
    evolve (weights k) 1 (state k u) s = state k (u+s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [evolve, ih, ← Nat.add_assoc]
    rfl

theorem pressure_zero (k u : ℕ) (i : Fin (2*middle k)) :
    oldPressure k u 0 i = stress (weights k) 1 (state k u) i :=
  predicted_true (s := 0) (x := state k u) rfl i

theorem floor_nonneg (hk : 0 < k) : 0 ≤ floorPressure k := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by decide : 0 < q)
  have hm : (q:ℝ) ≤ crowd k := Nat.cast_le.mpr (crowd_ge_q hk)
  rw [floorPressure, sub_nonneg, div_le_iff₀ (hq.trans_le hm)]
  nlinarith only [mul_le_mul_of_nonneg_left hm hq.le, sq_nonneg (q:ℝ)]

structure Stable (k u t : ℕ) : Prop where
  fixed : ∀ s, s < t →
    stiffness (weights k) 1 (state k (u+s)) = stiffness (weights k) 1 (state k u) ∧
    mobility (weights k) 1 (state k (u+s)) = mobility (weights k) 1 (state k u)
  lower : ∀ s, s < t → ∀ j, floorPressure k ≤ stress (weights k) 1 (state k (u+s)) j

structure LeftData (hN : N+1 = middle k) (u : ℕ) : Prop where
  geometry : UnitGeometry (state k u)
  equal : ∀ a b : Fin (2*middle k), b.val = a.val+1 →
    skipWeight (weights k) 1 (state k u) a ≠ 0 →
    weights k a.castSucc = weights k b.succ
  closed : ∀ i j, j ∉ Set.range (halfGap (half_length hN)) →
    stiffness (weights k) 1 (state k u) (halfGap (half_length hN) i) j = 0
  mixing : MixingData (leftTransition hN u) (leftWeight hN u)

variable {hN : N+1 = middle k}

theorem LeftData.invariant (hk : 0 < k) (h : LeftData hN u) (j : Fin (N+1)) :
    (∑ i, leftWeight hN u i * leftTransition hN u i j) = leftWeight hN u j :=
  half_invariant (half_length hN) _ _ (stiffness_symm (weights k) 1 (state k u))
    h.closed (wireWeight_column h.equal (weights_pos hk) h.geometry) j

theorem LeftData.step (hk : 0 < k) (h : LeftData hN u) (hs : Stable k u t) :
    ∀ s, s < t → ∀ i, leftPressure hN u (s+1) i ≤
      ∑ j, leftTransition hN u i j * leftPressure hN u s j :=
  predicted_half_stage hk zero_lt_one hN u t hs.fixed h.closed
    (fun s hst => (floor_nonneg hk).trans (hs.lower s hst _))

/-- Duration, mass and pointwise cap at the same tentative contact. No
assumption on duration, support at the finish, or the graph after contact. -/
theorem stage_end (hk : 2 ≤ k) (h : LeftData hN u) (hs : Stable k u t)
    (f g : Fin (N+1)) (prev : Fin (2*middle k))
    (hplace : 7+2*pads k ≤ f.val)
    (hdata : WindowData k (weights k) (state k u) (halfGap (half_length hN) f) prev)
    (hpulse : (q:ℝ)+1/2 ≤ stress (weights k) 1 (state k u) prev)
    (hstrict : ∀ j : Fin (2*middle k), prev.val ≤ j.val → j.val ≤ f.val+2 →
      (q:ℝ) < stress (weights k) 1 (state k u) j)
    (hstart : excess (q:ℝ) (leftWeight hN u) (leftPressure hN u 0) ≤ 2/(q:ℝ))
    (hclip : Monotone fun i => min (leftPressure hN u t i - (q:ℝ)) 0)
    (hpair : leftPressure hN u t f + leftPressure hN u t g ≤ 2*(q:ℝ))
    (hright : (q:ℝ) < leftPressure hN u t g) :
    q^170*k^2 < t ∧
      excess (q:ℝ) (leftWeight hN u) (leftPressure hN u t) ≤ 1/(50*(q:ℝ)) ∧
      ∀ i, leftPressure hN u t i ≤ (q:ℝ)+3/50 := by
  have hk' : 0 < k := by omega
  have hend := (switch_prefix _ f g hclip hpair hright).1
  have hw := window_wait (t := t) hk (weights_pos hk') h.geometry hdata
    (fun s ht => by rw [restart_state]; exact hs.fixed s ht)
    (fun s ht => by rw [restart_state]; exact hs.lower s ht) hpulse hstrict hend.le
  let next : Fin (N+1) → Fin (N+1) := fun i => ⟨min (i.val+1) N, by omega⟩
  have hn (i : Fin (N+1)) (_ : i ≠ 0) (hi : i.val < N) :
      (next i).val = i.val+1 := min_eq_left hi
  exact ⟨hw, stage_terminal hk' hN h.mixing.positive (half_row_sum _ _ _)
    (fun i => wireWeight_pos (weights_pos hk') h.geometry _) (h.invariant hk')
    h.mixing.lower h.mixing.upper h.mixing.endColumn next hn
    (fun i hi hi' => h.mixing.transition i _ hi (hn i hi hi')) t hw
    (leftPressure hN u) hstart (h.step hk' hs) f g (stage_position hN hplace)
    hclip hpair hright⟩

#print axioms MixingData.transition
#print axioms restart_state
#print axioms pressure_zero
#print axioms floor_nonneg
#print axioms LeftData.invariant
#print axioms LeftData.step
#print axioms stage_end

end HK.Wire.Plan
end
