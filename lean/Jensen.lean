import Challenge
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HK.Wire

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ}

private theorem two_terms (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i)
    (i j : Fin n) (hne : i ≠ j) : f i + f j ≤ ∑ k, f k := by
  have h : ({i,j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  simpa [Finset.sum_insert, hne] using
    Finset.sum_le_sum_of_subset_of_nonneg (f := f) h (fun a _ _ => hf a)

/-- A single pair of entries gives a lower bound on the row variance.
The inequality also covers pairs with coincident indices. -/
theorem row_variance (p x : Fin n → ℝ) (y : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hrow : (∑ i, p i) = 1) (hy : y = ∑ i, p i * x i) (i j : Fin n) :
    p i * p j * (x i - x j)^2 ≤ (∑ k, p k * (x k)^2) - y^2 := by
  have hv : (∑ k, p k * (x k - y)^2) = (∑ k, p k * (x k)^2) - y^2 := by
    calc
      _ = ∑ k, (p k * (x k)^2 - p k * x k * (2*y) + p k * y^2) :=
        Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, hrow, ← hy]
        ring
  rw [← hv]
  have hpos (k : Fin n) : 0 ≤ p k * (x k - y)^2 :=
    mul_nonneg (hp k) (sq_nonneg _)
  by_cases heq : i = j
  · rw [heq, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact Finset.sum_nonneg fun k _ => hpos k
  have hbound : p i + p j ≤ 1 := (two_terms p hp i j heq).trans_eq hrow
  refine le_trans ?_ (two_terms (fun k => p k * (x k - y)^2) hpos i j heq)
  refine le_trans ?_ (mul_le_of_le_one_left (add_nonneg (hpos i) (hpos j)) hbound)
  rw [← sub_nonneg]
  convert sq_nonneg (p i * (x i - y) + p j * (x j - y)) using 1
  ring

/-- Jensen dissipation with one selected transition per row of S.
Invariant weights can have total mass different from one. -/
theorem jensen_drop (hp : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, (∑ j, P i j) = 1)
    (hw : ∀ i, 0 ≤ w i) (hinv : ∀ j, (∑ i, w i * P i j) = w j)
    (x y : Fin n → ℝ) (hy : ∀ i, y i = ∑ j, P i j * x j)
    (S : Finset (Fin n)) (next : Fin n → Fin n) (γ : ℝ)
    (hγ : ∀ i ∈ S, γ ≤ w i * P i i * P i (next i)) :
    γ * (∑ i ∈ S, (x i - x (next i))^2) ≤
      (∑ i, w i * (x i)^2) - ∑ i, w i * (y i)^2 := by
  have hid : (∑ i, w i * ∑ j, P i j * (x j)^2) = ∑ j, w j * (x j)^2 := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hinv]
  have hv (i : Fin n) := mul_le_mul_of_nonneg_left
    (row_variance (P i) x (y i) (hp i) (hrow i) (hy i) i (next i)) (hw i)
  rw [← hid, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ S) ?_)
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_sub]
    refine le_trans (mul_le_mul_of_nonneg_right (hγ i hi) (sq_nonneg _)) ?_
    simpa only [mul_assoc] using hv i
  · intro i _ _
    rw [← mul_sub]
    exact (mul_nonneg (hw i)
      (mul_nonneg (mul_nonneg (hp i i) (hp i (next i))) (sq_nonneg _))).trans (hv i)

/-- A finite interval of updates charges the sum of all squared differences
to the initial weighted square sum. -/
theorem jensen_budget (hp : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, (∑ j, P i j) = 1)
    (hw : ∀ i, 0 ≤ w i) (hinv : ∀ j, (∑ i, w i * P i j) = w j)
    (x : ℕ → Fin n → ℝ) (T : ℕ)
    (hstep : ∀ t, t < T → ∀ i, x (t+1) i = ∑ j, P i j * x t j)
    (S : Finset (Fin n)) (next : Fin n → Fin n) (γ : ℝ)
    (hγ : ∀ i ∈ S, γ ≤ w i * P i i * P i (next i)) :
    (∑ t ∈ Finset.range T, γ * ∑ i ∈ S, (x t i - x t (next i))^2) ≤
      ∑ i, w i * (x 0 i)^2 := by
  let E (t : ℕ) := ∑ i, w i * (x t i)^2
  have he : (∑ t ∈ Finset.range T, (E t - E (t+1))) = E 0 - E T := by
    rw [← neg_sub, ← Finset.sum_range_sub E, ← Finset.sum_neg_distrib]
    simp only [neg_sub]
  calc
    _ ≤ ∑ t ∈ Finset.range T, (E t - E (t+1)) := by
      refine Finset.sum_le_sum fun t ht => ?_
      exact jensen_drop hp hrow hw hinv (x t) (x (t+1))
        (hstep t (Finset.mem_range.mp ht)) S next γ hγ
    _ = E 0 - E T := he
    _ ≤ _ := sub_le_self _ (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))

/-- Some step in every nonempty interval has a small squared difference sum. -/
theorem jensen_small_step (hp : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, (∑ j, P i j) = 1)
    (hw : ∀ i, 0 ≤ w i) (hinv : ∀ j, (∑ i, w i * P i j) = w j)
    (x : ℕ → Fin n → ℝ) (T : ℕ) (hT : 0 < T)
    (hstep : ∀ t, t < T → ∀ i, x (t+1) i = ∑ j, P i j * x t j)
    (S : Finset (Fin n)) (next : Fin n → Fin n) (γ : ℝ)
    (hγ : ∀ i ∈ S, γ ≤ w i * P i i * P i (next i)) :
    ∃ t : ℕ, t < T ∧ (T : ℝ) * (γ * ∑ i ∈ S, (x t i - x t (next i))^2) ≤
      ∑ i, w i * (x 0 i)^2 := by
  let G (t : ℕ) := γ * ∑ i ∈ S, (x t i - x t (next i))^2
  obtain ⟨t, ht, hm⟩ := Finset.exists_min_image (Finset.range T) G
    ⟨0, Finset.mem_range.mpr hT⟩
  refine ⟨t, Finset.mem_range.mp ht, ?_⟩
  refine le_trans ?_ (jensen_budget hp hrow hw hinv x T hstep S next γ hγ)
  have hl : (∑ _s ∈ Finset.range T, G t) ≤ ∑ s ∈ Finset.range T, G s :=
    Finset.sum_le_sum hm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hl
  exact hl

#print axioms row_variance
#print axioms jensen_drop
#print axioms jensen_budget
#print axioms jensen_small_step

end HK.Wire
