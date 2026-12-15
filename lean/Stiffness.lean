import Challenge
import Cut
import Mathlib.Data.Matrix.Basic

noncomputable section
namespace HK.Wire
variable {n : ℕ}

def gaps (x : Fin (n+1) → ℝ) (l : Fin n) : ℝ := x l.succ - x l.castSucc

def spans (i j : Fin (n+1)) (l : Fin n) : ℝ :=
  if i.val ≤ l.val ∧ l.val < j.val then 1 else 0

def link (w : Fin (n+1) → ℕ) (R : ℝ) (x : Fin (n+1) → ℝ)
    (i j : Fin (n+1)) : ℝ :=
  if |x j - x i| ≤ R then (w i:ℝ)*w j else 0

/-- Each interaction contributes its mass product to each pair of gaps it spans. -/
def stiffness (w : Fin (n+1) → ℕ) (R : ℝ) (x : Fin (n+1) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b =>
    ∑ i, ∑ j, (link w R x i j * spans i j a) * spans i j b

theorem stiffness_symm (w : Fin (n+1) → ℕ) (R : ℝ) (x : Fin (n+1) → ℝ)
    (a b : Fin n) : stiffness w R x a b = stiffness w R x b a := by
  unfold stiffness
  simp only [Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gaps_prefix (x : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    (∑ l : Fin n, if l.val < j.val then gaps x l else 0) = x j - x 0 := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    have he (l : Fin n) :
        (if l.val < i.succ.val then gaps x l else 0) =
        (if l.val < i.castSucc.val then gaps x l else 0) +
          if l = i then gaps x i else 0 := by
      by_cases h : l = i
      · subst l
        simp
      · have hn : l.val ≠ i.val := fun he => h (Fin.ext he)
        simp [h, show l.val < i.val+1 ↔ l.val < i.val by omega]
    simp_rw [he]
    rw [Finset.sum_add_distrib, ih]
    simp [gaps]

theorem span_gap_sum (x : Fin (n+1) → ℝ) (i j : Fin (n+1)) (h : i ≤ j) :
    (∑ l, spans i j l * gaps x l) = x j - x i := by
  have he (l : Fin n) : spans i j l * gaps x l =
      (if l.val < j.val then gaps x l else 0) -
      (if l.val < i.val then gaps x l else 0) := by
    unfold spans
    split_ifs <;> first | ring1 | omega
  simp_rw [he]
  rw [Finset.sum_sub_distrib, gaps_prefix, gaps_prefix]
  ring

/-- Convert the actual graph of the site profile into the pressure matrix.
No fixed graph, sorting, or assumption of a particular pattern of links. -/
theorem pressure_matrix (w : Fin (n+1) → ℕ) (R : ℝ) (x : Fin (n+1) → ℝ)
    (a : Fin n) :
    pressure w R x (a.val+1) = ∑ l, stiffness w R x a l * gaps x l := by
  simp only [stiffness, Matrix.of_apply, Finset.sum_mul, pressure]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  by_cases he : i.val ≤ a.val ∧ a.val < j.val
  · rw [span_gap_sum x i j (by omega)]
    simp [spans, he, show i.val < a.val+1 by omega, show a.val+1 ≤ j.val by omega,
      link, pull, mul_assoc, ite_mul]
  · simp [spans, he, show ¬ (i.val < a.val+1 ∧ a.val+1 ≤ j.val) by omega]

#print axioms stiffness_symm
#print axioms gaps_prefix
#print axioms span_gap_sum
#print axioms pressure_matrix

end HK.Wire
end
