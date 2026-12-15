import Challenge
import Front
import Spread
import Drift
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace HK

variable {n : ℕ} {R : ℝ} {x : Profile n} {a : Fin n}

private theorem center_loss (hR : 0 < R) (x : Profile n) (i : Fin n) (u : ℝ) :
    (∑ b ∈ neighbors R x i, (x b - u)) =
      ((neighbors R x i).card : ℝ) * (step R x i - u) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, step,
    mul_div_cancel₀ _ (degree_pos hR x i).ne']

/-- A lost neighbour must have started sufficiently far from the front
for its additional contacts to overcome all shared contacts. -/
theorem loss_cost (hR : 0 < R) (ha : Front R x a) (j : Fin n)
    (hj : j ∈ neighbors R x a \ neighbors R (step R x) a) :
    ((neighbors R x a).card : ℝ) * R <
      ((neighbors R x j \ neighbors R x a).card : ℝ) * (x j - x a) := by
  obtain ⟨hold, hnew⟩ := Finset.mem_sdiff.mp hj
  have hx := front_le ha j hold
  have hsep : R < step R x j - step R x a := by
    by_contra! hle
    exact hnew ((mem_iff _ _ _).mpr
      ⟨hle, (sub_nonpos.mpr (front_mono hR ha j hx)).trans hR.le⟩)
  have hsub : neighbors R x a ⊆ neighbors R x j := by
    intro i hi
    rw [mem_iff]
    constructor <;> linarith only [hx, front_le ha i hi, ((mem_iff x a j).mp hold).1,
      ((mem_iff x a i).mp hi).1]
  let f := neighbors R x j \ neighbors R x a
  have hcard : (f.card : ℝ) + (neighbors R x a).card = ((neighbors R x j).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hsum : (∑ b ∈ f, (x b - step R x a)) ≤ (f.card : ℝ) * (x j - x a + R) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro b hb
    linarith only [front_increases hR ha, ((mem_iff x j b).mp (Finset.mem_sdiff.mp hb).1).1]
  have he := Finset.sum_sdiff hsub (f := fun b => x b - step R x a)
  rw [center_loss hR x a, sub_self, mul_zero, add_zero, center_loss hR x j] at he
  have hgt := mul_lt_mul_of_pos_left hsep (degree_pos hR x j)
  rw [← he, ← hcard] at hgt
  change ((neighbors R x a).card : ℝ) * R < (f.card : ℝ) * (x j - x a)
  linarith only [hgt, hsum]

/-- Count all losses of the old front in terms of its own advance.
The front may simultaneously acquire new neighbours. -/
theorem loss_bound (hR : 0 < R) (ha : Front R x a) :
    ((neighbors R x a \ neighbors R (step R x) a).card : ℝ) * R ≤
      (n : ℝ) * (step R x a - x a) := by
  let lost := neighbors R x a \ neighbors R (step R x) a
  let k := ((neighbors R x a).card : ℝ)
  have hsum : (∑ _j ∈ lost, k * R) ≤ ∑ j ∈ lost, (n : ℝ) * (x j - x a) := by
    apply Finset.sum_le_sum
    intro j hj
    have hcard : ((neighbors R x j \ neighbors R x a).card : ℝ) ≤ n := by
      apply Nat.cast_le.mpr
      simpa using Finset.card_le_univ (neighbors R x j \ neighbors R x a)
    exact (loss_cost hR ha j hj).le.trans (mul_le_mul_of_nonneg_right hcard
      (sub_nonneg.mpr (front_le ha j (Finset.mem_sdiff.mp hj).1)))
  have hsub : lost ⊆ neighbors R x a := Finset.sdiff_subset
  have htotal : (∑ j ∈ lost, (x j - x a)) ≤ k * (step R x a - x a) := by
    rw [← show (∑ b ∈ neighbors R x a, (x b - x a)) =
      k * (step R x a - x a) from center_loss hR x a (x a)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => sub_nonneg.mpr (front_le ha i hi))
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  apply le_of_mul_le_mul_left _ (show 0 < k from degree_pos hR x a)
  change k * ((lost.card : ℝ) * R) ≤ k * ((n : ℝ) * (step R x a - x a))
  linarith only [hsum, mul_le_mul_of_nonneg_left htotal (Nat.cast_nonneg n)]

#print axioms loss_cost
#print axioms loss_bound

end HK
