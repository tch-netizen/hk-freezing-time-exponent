import Challenge
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HK.Wire

variable {n : ℕ} {P K : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}

/-- A nonnegative symmetric matrix with diagonal margin c has quadratic
form at least c times the sum of squares. -/
theorem quadratic_of_diagonal_dominance
    (hpos : ∀ i j, 0 ≤ K i j) (hsym : ∀ i j, K i j = K j i)
    (hdiag : ∀ i, c + (∑ j ∈ Finset.univ.erase i, K i j) ≤ K i i)
    (x : Fin n → ℝ) :
    c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * K i j * x j := by
  have row (i : Fin n) :
      2 * c * x i ^ 2 ≤ ∑ j, (2 * (x i * K i j * x j) -
        (K i j * x i ^ 2 - K j i * x j ^ 2)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    calc
      _ ≤ (2 * (x i * K i i * x i) - (K i i * x i ^ 2 - K i i * x i ^ 2)) +
          ∑ j ∈ Finset.univ.erase i, (-2 * x i ^ 2) * K i j := by
        rw [← Finset.mul_sum]
        linarith only [mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg (x i))]
      _ ≤ _ := by
        apply add_le_add le_rfl
        apply Finset.sum_le_sum
        intro j _
        rw [hsym j i]
        linarith only [mul_nonneg (hpos i j) (sq_nonneg (x i + x j))]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  have flip : (∑ i, ∑ j, K j i * x j ^ 2) = ∑ j, ∑ i, K j i * x j ^ 2 :=
    Finset.sum_comm
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [flip] at hsum
  linarith only [hsum]

private theorem power_intertwines (h : P * K = K * P.transpose) (t : ℕ) :
    P^t * K = K * (P^t).transpose := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Matrix.transpose_mul, mul_assoc, h, ← mul_assoc, ih, mul_assoc]
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← pow_succ', ← pow_succ]

/-- The weighted even-time return is a quadratic form in the time-t
row whenever the selected column of K is supported on its diagonal. -/
theorem even_return (h : P * K = K * P.transpose) (t : ℕ) (i : Fin n)
    (hcol : ∀ j, j ≠ i → K j i = 0) :
    (P^(2*t)) i i * K i i =
      ∑ j, ∑ k, (P^t) i j * K j k * (P^t) i k := by
  have hentry : (P^(2*t) * K) i i = (P^(2*t)) i i * K i i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro j _ hj
      rw [hcol j hj, mul_zero]
    · simp
  rw [← hentry, two_mul, pow_add, mul_assoc, power_intertwines h t]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]

/-- A time-t row retaining mass at least one half forces a quantitative
return at time 2t. No symmetry or stochasticity of P is required. -/
theorem pulse_kernel (hc : 0 ≤ c) (h : P * K = K * P.transpose)
    (hquad : ∀ x : Fin n → ℝ, c * (∑ j, x j ^ 2) ≤ ∑ j, ∑ k, x j * K j k * x k)
    (t : ℕ) (i : Fin n) (hcol : ∀ j, j ≠ i → K j i = 0)
    (hmass : 1 / 2 ≤ ∑ j, (P^t) i j) :
    c ≤ 4 * (n : ℝ) * ((P^(2*t)) i i * K i i) := by
  let x := (P^t) i
  have hcs : (∑ j, x j)^2 ≤ (n : ℝ) * (∑ j, x j^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) x
  have hhalf : 1 / 2 ≤ ∑ j, x j := hmass
  have hnorm : 1 ≤ 4 * (n : ℝ) * (∑ j, x j ^ 2) := by
    nlinarith only [hcs, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf 2]
  rw [even_return h t i hcol]
  calc
    c ≤ c * (4 * (n : ℝ) * (∑ j, x j ^ 2)) := le_mul_of_one_le_right hc hnorm
    _ = 4 * (n : ℝ) * (c * (∑ j, x j ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hquad x) (by positivity)

#print axioms quadratic_of_diagonal_dominance
#print axioms even_return
#print axioms pulse_kernel

end HK.Wire
