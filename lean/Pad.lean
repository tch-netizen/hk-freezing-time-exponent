import Challenge
import Comparisons
import PlanRates

/-! A fixed upper barrier for the initial part of the chain. Its
curvature counts only the self mass of the large pad sites and a
single unit at every site. This avoids dependence on the graph. -/
noncomputable section
namespace HK.Wire.Plan

variable {k i j : ℕ}

def padEnd (k : ℕ) := 6 + 2*pads k
def link (k i : ℕ) : ℝ := (leftMass k i:ℝ) * leftMass k (i+1)
def curve (j : ℕ) : ℝ := (j:ℝ)+(d:ℝ)^2*(((j+1)/2 - 3 : ℕ):ℝ)
def speed (k : ℕ) : ℝ := (q:ℝ)/(2*(crowd k:ℝ)^2)
def debt : ℝ := (q:ℝ)^2/2
def ceiling (k i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, (-(q:ℝ)*debt/(crowd k:ℝ)^2 + speed k*curve j)/link k (j+1)

theorem q_real : 0 < (q:ℝ) := by norm_num [q]

theorem crowd_pos (hk : 0 < k) : 0 < (crowd k:ℝ) :=
  q_real.trans_le (Nat.cast_le.mpr (crowd_ge_q hk))

theorem pad_limit (k : ℕ) : padEnd k + 2 ≤ middle k := by unfold padEnd middle; omega

theorem link_actual (a : Fin (2*middle k)) (ha : a.val < middle k) :
    (weights k a.castSucc:ℝ) * weights k a.succ = link k a.val := by
  change (leftMass k (min a.val (2*middle k-a.val)):ℝ) *
    leftMass k (min (a.val+1) (2*middle k-(a.val+1))) = _
  rw [min_eq_left (by omega : a.val ≤ 2*middle k-a.val),
    min_eq_left (by omega : a.val+1 ≤ 2*middle k-(a.val+1))]
  rfl

theorem link_lower (hi : i < padEnd k) : (q:ℝ) ≤ link k (i+1) := by
  have he := pad_limit k
  let a : Fin (2*middle k) := ⟨i+1,by omega⟩
  have ha : a.val = i+1 := rfl
  have h := (product_band a (by omega) (by omega)).1
  rwa [link_actual a (by omega),ha] at h

theorem pad_even (hi : 8 ≤ i) (hi' : i ≤ padEnd k) (he : i%2 = 0) : leftMass k i = d := by
  unfold padEnd at hi'
  unfold leftMass
  split_ifs <;> first | rfl | omega

theorem pad_odd (k : ℕ) (hi : 7 ≤ i) (ho : i%2 = 1) : leftMass k i = 1 := by
  unfold leftMass
  split_ifs <;> first | rfl | omega

theorem pad_link (hi : 7 ≤ i) (hi' : i ≤ padEnd k) : link k i = d := by
  unfold link
  by_cases hp : i%2 = 1
  · have hs : i+1 ≤ padEnd k := by unfold padEnd at *; omega
    rw [pad_odd k hi hp, pad_even (by omega) hs (by omega)]
    simp
  · rw [pad_even (by omega) hi' (by omega), pad_odd k (by omega : 7 ≤ i+1) (by omega)]
    simp

theorem curve_ge (j : ℕ) : (j:ℝ) ≤ curve j := le_add_of_nonneg_right (by positivity)

theorem curve_step (hi : 1 ≤ i) (hi' : i < padEnd k) :
    curve i - curve (i-1) ≤ (leftMass k (i+1):ℝ)^2 + 1 := by
  unfold curve
  rw [Nat.sub_add_cancel hi, Nat.cast_sub hi, Nat.cast_one]
  by_cases he : (i+1)/2 - 3 = i/2 - 3
  · rw [he]
    linarith only [sq_nonneg (leftMass k (i+1):ℝ)]
  · have hs : (i+1)/2 - 3 = i/2 - 3 + 1 := by omega
    rw [hs, Nat.cast_add, Nat.cast_one, pad_even (by omega) hi' (by omega)]
    exact le_of_eq (by ring)

theorem ceiling_zero (k : ℕ) : ceiling k 0 = 0 := by simp [ceiling]

theorem ceiling_slope (hj : j < padEnd k) :
    link k (j+1)*(ceiling k (j+1)-ceiling k j) =
      -(q:ℝ)*debt/(crowd k:ℝ)^2 + speed k * curve j := by
  rw [ceiling, Finset.sum_range_succ, ceiling, add_sub_cancel_left]
  exact mul_div_cancel₀ _ (q_real.trans_le (link_lower hj)).ne'

theorem link_first (k : ℕ) : link k 0 = crowd k ∧ link k 1 = q := by
  simp [link, leftMass]

theorem ceiling_one (k : ℕ) : ceiling k 1 = -debt/(crowd k:ℝ)^2 := by
  have h := ceiling_slope (k := k) (j := 0) (by unfold padEnd; omega)
  rw [(link_first k).2, ceiling_zero, sub_zero, show curve 0 = 0 by simp [curve],
    mul_zero, add_zero] at h
  apply mul_left_cancel₀ q_real.ne'
  rw [h]
  ring

theorem pads_large (hk : 0 < k) : 100 ≤ (pads k:ℝ) ∧ (q:ℝ)^5 ≤ pads k := by
  have h : q^5 ≤ pads k :=
    (show q^5 ≤ padScale by decide).trans (Nat.le_mul_of_pos_right _ hk)
  exact ⟨by exact_mod_cast ((by decide : 100 ≤ q^5).trans h), by exact_mod_cast h⟩

theorem crowd_pads (k : ℕ) : (crowd k:ℝ) = 1000*q*(pads k:ℝ) := by
  unfold crowd crowdScale pads
  push_cast
  ring

theorem pad_room (hk : 0 < k) (hi : i ≤ padEnd k) :
    (i:ℝ)+(q:ℝ)*debt*↑(q^2:ℕ) ≤ crowd k := by
  obtain ⟨hp,hbig⟩ := pads_large hk
  have hi' : (i:ℝ) ≤ 6+2*(pads k:ℝ) := by exact_mod_cast hi
  have hq : 1 ≤ (q:ℝ) := by norm_num [q]
  rw [crowd_pads,debt]
  push_cast
  linarith only [hp,hbig,hi',mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (pads k))]

theorem ceiling_terminal (hk : 0 < k) : 2/(q:ℝ) < ceiling k (padEnd k) := by
  let H := Finset.Ico (6+pads k) (padEnd k)
  have hp := (pads_large hk).1
  have hc : H.card = pads k := by rw [show H = _ from rfl, Nat.card_Ico]; unfold padEnd; omega
  have hJ : (padEnd k:ℝ) ≤ 3*(pads k:ℝ) := by unfold padEnd; push_cast; linarith
  refine prefix_terminal_scale (by norm_num [q]) hp (crowd_pads k)
    (by norm_num [d,q] : (d:ℝ) = 3*q/2) (rfl : debt = _) hJ ?_
  refine prefix_terminal (V := ceiling k) (A := fun j => link k (j+1))
    (T := curve) (H := H) q_real (crowd_pos hk) (by unfold debt; positivity)
    (by norm_num [d]) (by positivity) (ceiling_zero k)
    (fun _ hj => link_lower hj) (fun j _ => (Nat.cast_nonneg _).trans (curve_ge j))
    (fun _ hj => ceiling_slope hj) ?_ ?_ ?_
  · exact fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  · rw [hc]; linarith
  · intro j hj
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hj
    refine ⟨pad_link (by omega) hr, ?_⟩
    have h : (pads k:ℝ) ≤ 2*(((j+1)/2 - 3 : ℕ):ℝ) := by
      exact_mod_cast (show pads k ≤ 2*((j+1)/2-3) by omega)
    unfold curve
    linarith only [Nat.cast_nonneg (α := ℝ) j,
      mul_le_mul_of_nonneg_left h (sq_nonneg (d:ℝ))]

#print axioms q_real
#print axioms crowd_pos
#print axioms pad_limit
#print axioms link_actual
#print axioms link_lower
#print axioms pad_even
#print axioms pad_odd
#print axioms pad_link
#print axioms curve_ge
#print axioms curve_step
#print axioms ceiling_zero
#print axioms ceiling_slope
#print axioms link_first
#print axioms ceiling_one
#print axioms pads_large
#print axioms crowd_pads
#print axioms pad_room
#print axioms ceiling_terminal

end HK.Wire.Plan
end
