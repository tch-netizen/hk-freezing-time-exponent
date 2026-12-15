import Challenge
import Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact pressure identity, without assuming any particular neighbour graph.
The cut at r separates the labels at sites with index < r from the rest. -/

noncomputable section
namespace HK.Wire
variable {n : ℕ}

def pull (w : Fin n → ℕ) (R : ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if |x j - x i| ≤ R then (w i:ℝ) * w j * (x j - x i) else 0

def pressure (w : Fin n → ℕ) (R : ℝ) (x : Fin n → ℝ) (r : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i.val < r ∧ r ≤ j.val then pull w R x i j else 0

theorem pull_swap (w : Fin n → ℕ) (R : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    pull w R x j i = -pull w R x i j := by
  unfold pull
  rw [abs_sub_comm (x i)]
  split <;> ring

theorem pressure_prefix (w : Fin n → ℕ) (R : ℝ) (x : Fin n → ℝ) (r : ℕ) :
    pressure w R x r =
      ∑ i : Fin n, if i.val < r then ∑ j, pull w R x i j else 0 := by
  let l := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < r)
  have hz : (∑ i ∈ l, ∑ j ∈ l, pull w R x i j) = 0 := by
    have hh : (∑ i ∈ l, ∑ j ∈ l, pull w R x i j) =
        -(∑ i ∈ l, ∑ j ∈ l, pull w R x i j) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => pull_swap w R x i j
    linarith
  have he (i : Fin n) :
      (∑ j : Fin n, if i.val < r ∧ r ≤ j.val then pull w R x i j else 0) =
      if i.val < r then (∑ j, pull w R x i j) - ∑ j ∈ l, pull w R x i j else 0 := by
    by_cases hi : i.val < r
    · simp only [hi, true_and, if_true, l, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val < r <;> simp [hj, show r ≤ j.val ↔ ¬ j.val < r from not_lt.symm]
    · simp [hi]
  unfold pressure
  simp_rw [he]
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_sub_distrib]
  exact sub_eq_self.mpr hz

theorem pressure_difference (w : Fin n → ℕ) (R : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    pressure w R x (i.val+1) - pressure w R x i.val = ∑ j, pull w R x i j := by
  rw [pressure_prefix, pressure_prefix, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    by_cases h : j.val < i.val
    · simp [h, Nat.lt_succ_of_lt h]
    · simp [h, show ¬ j.val < i.val + 1 by omega]
  · simp

theorem pressure_velocity {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 < R)
    (x : Fin n → ℝ) (i : Fin n) :
    (w i:ℝ) * (∑ j ∈ heard R x i, (w j:ℝ)) * (siteMean w R x i - x i) =
      pressure w R x (i.val+1) - pressure w R x i.val := by
  rw [mul_assoc, site_drift hw hR, pressure_difference, Finset.mul_sum, heard,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp [pull, mul_assoc]

theorem pressure_velocity_div {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) {R : ℝ}
    (hR : 0 < R) (x : Fin n → ℝ) (i : Fin n) :
    siteMean w R x i - x i = (pressure w R x (i.val+1) - pressure w R x i.val) /
      ((w i:ℝ) * (∑ j ∈ heard R x i, (w j:ℝ))) := by
  have hi : i ∈ heard R x i := by simp [heard, hR.le]
  have hd : 0 < ∑ j ∈ heard R x i, (w j:ℝ) :=
    Finset.sum_pos (fun j _ => Nat.cast_pos.mpr (hw j)) ⟨i,hi⟩
  rw [eq_div_iff (mul_pos (Nat.cast_pos.mpr (hw i)) hd).ne', mul_comm]
  exact pressure_velocity hw hR x i

#print axioms pull_swap
#print axioms pressure_prefix
#print axioms pressure_difference
#print axioms pressure_velocity
#print axioms pressure_velocity_div

end HK.Wire
end
