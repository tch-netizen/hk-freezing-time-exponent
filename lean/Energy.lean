import Challenge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace HK

/-- Energy of the labelled profile, counting ordered pairs and capping at R². -/
noncomputable def energy {n : ℕ} (R : ℝ) (x : Profile n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, min ((x i - x j)^2) (R^2)

private theorem pair_difference (u v w z : ℝ) :
    (u - v)^2 - (w - z)^2 =
      ((w - u) + (z - v))^2 - 2 * (w - u) * (w - v) -
        2 * (z - v) * (z - u) := by
  ring

/-- The mixed term in one row cancels because the row mean is the new opinion. -/
private theorem mean_residual {n : ℕ} {R : ℝ} (hR : 0 < R)
    (x : Profile n) (i : Fin n) :
    (∑ j : Fin n, if |x j - x i| ≤ R then
        2 * (step R x i - x i) * (step R x i - x j) else 0) = 0 := by
  have hmem : i ∈ neighbors R x i := by simp [neighbors, hR.le]
  have hcard : 0 < (neighbors R x i).card := Finset.card_pos.mpr ⟨i, hmem⟩
  have hne : ((neighbors R x i).card : ℝ) ≠ 0 := by positivity
  rw [← Finset.sum_filter]
  change (∑ j ∈ neighbors R x i, 2 * (step R x i - x i) *
    (step R x i - x j)) = 0
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hmul : ((neighbors R x i).card : ℝ) * step R x i =
      ∑ j ∈ neighbors R x i, x j := by
    rw [step, mul_div_cancel₀ _ hne]
  rw [hmul, sub_self, mul_zero]

/-- Bound the change in each ordered pair. At equality with the radius the
active branch applies. The new pair need not be in the old neighborhood. -/
private theorem pair_lower {n : ℕ} {R : ℝ} (hR : 0 < R)
    (x y : Profile n) (i j : Fin n) :
    (if j = i then 4 * (y i - x i)^2 else 0) -
    (if |x j - x i| ≤ R then 2 * (y i - x i) * (y i - x j) else 0) -
    (if |x i - x j| ≤ R then 2 * (y j - x j) * (y j - x i) else 0) ≤
    min ((x i - x j)^2) (R^2) - min ((y i - y j)^2) (R^2) := by
  rw [abs_sub_comm (x j) (x i)]
  by_cases h : |x i - x j| ≤ R
  · have hs : (x i - x j)^2 ≤ R^2 := sq_le_sq.mpr (by rwa [abs_of_pos hR])
    rw [if_pos h, if_pos h, min_eq_left hs]
    refine le_trans ?_ (sub_le_sub_left (min_le_left _ _) _)
    rw [pair_difference]
    apply sub_le_sub_right
    apply sub_le_sub_right
    by_cases he : j = i
    · subst j
      rw [if_pos rfl]
      exact le_of_eq (by ring)
    · rw [if_neg he]
      exact sq_nonneg _
  · have hs : R^2 ≤ (x i - x j)^2 := sq_le_sq.mpr (by
      rw [abs_of_pos hR]
      exact (lt_of_not_ge h).le)
    have hne : j ≠ i := by
      intro he
      subst j
      exact h (by simp [hR.le])
    rw [if_neg h, if_neg h, if_neg hne, min_eq_right hs, sub_zero, sub_zero]
    exact sub_nonneg.mpr (min_le_right _ _)

/-- Retaining all diagonal terms controls the entire squared displacement. -/
theorem energy_drop_sum {n : ℕ} {R : ℝ} (hR : 0 < R) (x : Profile n) :
    (∑ i : Fin n, 4 * (step R x i - x i)^2) ≤
      energy R x - energy R (step R x) := by
  let m : Fin n → Fin n → ℝ := fun i j =>
    if |x j - x i| ≤ R then 2 * (step R x i - x i) * (step R x i - x j) else 0
  have hz : (∑ i : Fin n, ∑ j : Fin n, m i j) = 0 :=
    Finset.sum_eq_zero (fun i _ => mean_residual hR x i)
  have hz' : (∑ i : Fin n, ∑ j : Fin n, m j i) = 0 := by
    rw [Finset.sum_comm]
    exact hz
  have hs :
      (∑ i : Fin n, ∑ j : Fin n, ((if j = i then 4 * (step R x i - x i)^2
        else 0) - m i j - m j i)) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        (min ((x i - x j)^2) (R^2) -
          min ((step R x i - step R x j)^2) (R^2)) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
      (fun j _ => pair_lower hR x (step R x) i j))
  simp only [Finset.sum_sub_distrib, hz, hz', sub_zero] at hs
  simpa [energy] using hs

theorem energy_drop {n : ℕ} {R : ℝ} (hR : 0 < R) (x : Profile n) (a : Fin n) :
    4 * (step R x a - x a)^2 ≤ energy R x - energy R (step R x) := by
  refine le_trans ?_ (energy_drop_sum hR x)
  exact Finset.single_le_sum (f := fun i => 4 * (step R x i - x i)^2)
    (fun i _ => by positivity) (Finset.mem_univ a)

#print axioms energy_drop_sum
#print axioms energy_drop

end HK
