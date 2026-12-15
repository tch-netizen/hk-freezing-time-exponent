import Challenge
import Pad
import Intervals

/-! Cumulative deviations through the pad, on the actual trajectory. -/
noncomputable section
namespace HK.Wire.Plan

variable {k j i u s r N : ℕ}

def point (k i : ℕ) : Fin (size k) :=
  ⟨min i (2*middle k), Nat.lt_succ_of_le (min_le_right _ _)⟩

def cut (k i : ℕ) : Fin (2*middle k) :=
  ⟨min i (2*middle k-1), by have h := pad_limit k; omega⟩

def stretch (k u i : ℕ) : ℝ :=
  state k u (point k (i+1)) - state k u (point k 0) -
    ∑ j ∈ Finset.range (i+1), (q:ℝ)/link k j

def Upper (k u : ℕ) : Prop := ∀ i, i ≤ padEnd k → stretch k u i ≤ ceiling k i

def padPull (k u s i : ℕ) := oldPressure k u s (cut k i)

theorem point_val (hi : i ≤ 2*middle k) : (point k i).val = i := min_eq_left hi

theorem cut_val (hi : i < middle k) : (cut k i).val = i :=
  min_eq_left (by omega)

theorem cut_left (hi : i < middle k) : (cut k i).castSucc = point k i :=
  Fin.ext ((cut_val hi).trans (point_val (by omega)).symm)

theorem cut_right (hi : i < middle k) : (cut k i).succ = point k (i+1) := by
  apply Fin.ext
  rw [Fin.val_succ, cut_val hi, point_val (by omega)]

theorem pad_plain (hr : r ≤ k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (hi : i ≤ padEnd k) (j : Fin (2*middle k)) :
    stiffness (weights k) 1 (state k u) (cut k i) j =
      if j = cut k i then link k i else 0 := by
  have hl := pad_limit k
  have ht := cut_val (show i < middle k by omega)
  rw [unpaired_stiffness hx hs _ ?_, link_actual _ (by omega), ht]
  intro v hv t hh ht' ht''
  unfold padEnd at hi
  unfold middle at hh
  omega

theorem pad_weight (hr : r ≤ k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (hi : i ≤ padEnd k) :
    wireWeight (weights k) (state k u) (cut k i) = (link k i)⁻¹ := by
  simp only [wireWeight, pad_plain hr hx hs hi, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem pad_pull (hr : r ≤ k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (hi : i ≤ padEnd k) (s : ℕ) :
    padPull k u s i = link k i *
      (state k (u+s) (point k (i+1))-state k (u+s) (point k i)) := by
  have ht : i < middle k := by have := pad_limit k; omega
  rw [← restart_state]
  simp only [padPull, oldPressure, predicted, pad_plain hr hx hs hi, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, gaps, cut_left ht, cut_right ht]

theorem link_pos (hk : 0 < k) (i : ℕ) : 0 < link k i :=
  mul_pos (Nat.cast_pos.mpr (left_mass_pos hk _)) (Nat.cast_pos.mpr (left_mass_pos hk _))

def deviation (k u i : ℕ) :=
  state k u (point k (i+1))-state k u (point k i)-(q:ℝ)/link k i

theorem stretch_zero (k u : ℕ) : stretch k u 0 = deviation k u 0 := by
  simp [stretch,deviation]

theorem stretch_diff (k u j : ℕ) : stretch k u (j+1)-stretch k u j = deviation k u (j+1) := by
  rw [stretch, stretch, Finset.sum_range_succ (n := j+1), deviation]
  ring

theorem stretch_sum (k u i : ℕ) :
    stretch k u i = ∑ j ∈ Finset.range (i+1), deviation k u j := by
  induction i with
  | zero => simp [stretch_zero]
  | succ i ih =>
    rw [Finset.sum_range_succ, ← ih]
    linarith only [stretch_diff k u i]

theorem deviation_mul (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (hi : i ≤ padEnd k) (s : ℕ) :
    padPull k u s i = (q:ℝ) + link k i * deviation k (u+s) i := by
  rw [pad_pull hr hx hs hi, deviation, mul_sub _ _ ((q:ℝ)/link k i),
    mul_div_cancel₀ _ (link_pos hk i).ne']
  ring

theorem initial_deviation (hk : 0 < k) (hi : i ≤ padEnd k) :
    deviation k 0 i = (if i ≤ 1 then -1/(crowd k:ℝ) else 1/(crowd k:ℝ)^2) / link k i := by
  have ht : i < middle k := by have := pad_limit k; omega
  have ha := cut_val ht
  have h := initial_mass_gap hk (cut k i).castSucc (cut k i).succ rfl
  rw [link_actual _ (by omega), show (cut k i).castSucc.val = i from ha,
    min_eq_left (by omega : i ≤ 2*middle k-1-i), ha, cut_left ht, cut_right ht] at h
  apply mul_left_cancel₀ (link_pos hk i).ne'
  rw [deviation, mul_div_cancel₀ _ (link_pos hk i).ne', mul_sub,
    mul_div_cancel₀ _ (link_pos hk i).ne']
  change link k i * (initial k (point k (i+1)) - initial k (point k i)) - (q:ℝ) = _
  rw [h]
  split <;> ring

theorem upper_initial (hk : 0 < k) : Upper k 0 := by
  have hm := crowd_pos hk
  have hq := q_real
  have hh : 1 ≤ padEnd k := by unfold padEnd; omega
  have hz : stretch k 0 0 ≤ 0 := by
    rw [stretch_zero, initial_deviation hk (by omega : 0 ≤ padEnd k), if_pos (by decide : 0 ≤ 1),
      (link_first k).1]
    exact div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hm.le) hm.le
  intro i hi
  by_cases he : i = 0
  · rw [he,ceiling_zero]
    exact hz
  refine prefix_initial (A := fun j => link k (j+1)) (T := curve) (K := q^2)
    (B := debt) hq hm (by unfold debt; positivity) (by unfold debt; push_cast; linarith)
    (ceiling_zero k) (fun j hj => link_lower (by omega)) (fun j _ => curve_ge j)
    (fun j hj => ceiling_slope (by omega)) (by omega) ?_ ?_ (pad_room hk hi)
  · have h := stretch_diff k 0 0
    rw [initial_deviation hk hh, if_pos (by decide : 1 ≤ 1), (link_first k).2, div_div]
      at h
    linarith only [hz,h]
  · intro j hj hj'
    rw [stretch_diff, initial_deviation hk (by omega : j+1 ≤ padEnd k),
      if_neg (by omega : ¬ j+1 ≤ 1), div_div]
    rw [mul_comm (q:ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (link_lower (by omega)) (by positivity))

#print axioms point_val
#print axioms cut_val
#print axioms cut_left
#print axioms cut_right
#print axioms pad_plain
#print axioms pad_weight
#print axioms pad_pull
#print axioms link_pos
#print axioms stretch_zero
#print axioms stretch_diff
#print axioms stretch_sum
#print axioms deviation_mul
#print axioms initial_deviation
#print axioms upper_initial

end HK.Wire.Plan
end
