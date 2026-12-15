import Challenge
import Stiffness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! Derive the pressure operator of a frozen **one-step** interaction graph.
No assumption about the next graph is used here. -/
noncomputable section
namespace HK.Wire
variable {n : ℕ}

def mobility (w : Fin (n+1) → ℕ) (R : ℝ) (x : Fin (n+1) → ℝ)
    (j : Fin (n+1)) : ℝ :=
  ((w j:ℝ) * ∑ a ∈ heard R x j, (w a:ℝ))⁻¹

def incidence (j : Fin (n+1)) (a : Fin n) : ℝ :=
  (if a.castSucc = j then 1 else 0) - (if a.succ = j then 1 else 0)

def stress (w : Fin (n+1) → ℕ) (R : ℝ) (x : Fin (n+1) → ℝ) (i : Fin n) : ℝ :=
  pressure w R x (i.val+1)

def laplace (v : Fin (n+1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => ∑ j, incidence j a * (v j * incidence j b)

def operator (K : Matrix (Fin n) (Fin n) ℝ) (v : Fin (n+1) → ℝ) :=
  1 - K * laplace v

theorem pressure_ends (w : Fin (n+1) → ℕ) (R : ℝ) (x : Fin (n+1) → ℝ) :
    pressure w R x 0 = 0 ∧ pressure w R x (n+1) = 0 := by
  simp [pressure, show ∀ j : Fin (n+1), ¬ n+1 ≤ j.val from fun j => j.isLt.not_le]

private theorem right_cut (w : Fin (n+1) → ℕ) (R : ℝ) (x : Fin (n+1) → ℝ)
    (j : Fin (n+1)) :
    (∑ a : Fin n, (if a.castSucc = j then 1 else 0) * stress w R x a) =
    pressure w R x (j.val+1) := by
  by_cases h : j.val < n
  · let k : Fin n := ⟨j.val,h⟩
    have he : ∀ a : Fin n, a.castSucc = j ↔ a = k := fun a =>
      ⟨fun e => Fin.ext (show a.val = j.val from congrArg (@Fin.val (n+1)) e),
        fun e => by rw [e]; exact Fin.ext rfl⟩
    simp only [he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  · have he : ∀ a : Fin n, a.castSucc ≠ j := by
      intro a he
      have : a.val = j.val := congrArg (@Fin.val (n+1)) he
      omega
    simp only [if_neg (he _), zero_mul, Finset.sum_const_zero]
    rw [show j.val = n by omega, (pressure_ends w R x).2]

private theorem left_cut (w : Fin (n+1) → ℕ) (R : ℝ) (x : Fin (n+1) → ℝ)
    (j : Fin (n+1)) :
    (∑ a : Fin n, (if a.succ = j then 1 else 0) * stress w R x a) =
    pressure w R x j.val := by
  cases j using Fin.cases with
  | zero => simp [(pressure_ends w R x).1]
  | succ j => simp [stress]

theorem velocity_incidence {w : Fin (n+1) → ℕ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R) (x : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    siteMean w R x j - x j =
      mobility w R x j * ∑ a, incidence j a * stress w R x a := by
  simp only [incidence, sub_mul, Finset.sum_sub_distrib, left_cut, right_cut]
  rw [pressure_velocity_div hw hR, div_eq_mul_inv, mul_comm]
  rfl

theorem weighted_laplace_symm (v : Fin (n+1) → ℝ) : (laplace v).transpose = laplace v := by
  ext a b
  rw [Matrix.transpose_apply, laplace, Matrix.of_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem operator_intertwines {K : Matrix (Fin n) (Fin n) ℝ}
    (hs : K.transpose = K) (v : Fin (n+1) → ℝ) :
    operator K v * K = K * (operator K v).transpose := by
  simp only [operator, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    weighted_laplace_symm, hs, sub_mul, mul_sub, one_mul, mul_one, mul_assoc]

theorem gap_flow {w : Fin (n+1) → ℕ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R) (x : Fin (n+1) → ℝ) (a : Fin n) :
    gaps (siteMean w R x) a =
      gaps x a - ∑ b, laplace (mobility w R x) a b * stress w R x b := by
  have he : (∑ b, laplace (mobility w R x) a b * stress w R x b) =
      ∑ j, incidence j a * (siteMean w R x j - x j) := by
    simp only [laplace, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [velocity_incidence hw hR]
    simp only [Finset.mul_sum, mul_assoc]
  rw [he]
  simp only [incidence, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, gaps]
  ring

/-- Apply the old stiffness to the new gaps. This gives tentative pressures
even when a link is just about to appear or disappear. -/
theorem tentative_flow {w : Fin (n+1) → ℕ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R) (x : Fin (n+1) → ℝ) (a : Fin n) :
    (∑ b, stiffness w R x a b * gaps (siteMean w R x) b) =
      ∑ b, operator (stiffness w R x) (mobility w R x) a b * stress w R x b := by
  simp_rw [gap_flow hw hR]
  simp only [operator, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    mul_sub, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← pressure_matrix]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

#print axioms pressure_ends
#print axioms velocity_incidence
#print axioms weighted_laplace_symm
#print axioms operator_intertwines
#print axioms gap_flow
#print axioms tentative_flow

end HK.Wire
end
