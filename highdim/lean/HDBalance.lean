import Challenge
import HDOverlap

/-!
Signed balance of contact weights tested against arbitrary nonnegative
label values. No derivatives and no assumption on new or lost contacts.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


def exchange (x : VectorProfile n d) (h : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (h i - h j) * ⟪update 1 x i - update 1 x j, v x i + v x j⟫

def direct (x : VectorProfile n d) (h : Fin n → ℝ) (i j : Fin n) : ℝ :=
  h i * ⟪update 1 x i - update 1 x j, v x i + v x j⟫

def residual (x : VectorProfile n d) (i j : Fin n) : ℝ :=
  ⟪v x i, update 1 x i - x j⟫

theorem residual_row (x : VectorProfile n d) (i : Fin n) :
    (∑ j ∈ listeners 1 x i, residual x i j) = 0 := by
  unfold residual
  rw [← inner_sum, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  change ⟪v x i, deg x i • update 1 x i - ∑ j ∈ listeners 1 x i, x j⟫ = 0
  rw [row_update,sub_self,inner_zero_right]

private theorem balance_identity (a b c : EuclideanSpace ℝ (Fin d)) :
    ‖a‖^2 - ‖a-(b-c)‖^2 = ‖b+c‖^2 -
      2 * ⟪a-(b-c), b+c⟫ + 4 * ⟪b,a-b⟫ := by
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_add_sq_real]
  simp only [inner_sub_left, inner_add_right, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm a b,real_inner_comm b c]
  ring

theorem balance_pair (x : VectorProfile n d) (i j : Fin n) :
    ‖x i - x j‖^2 - ‖update 1 x i - update 1 x j‖^2 =
      ‖v x i + v x j‖^2 - 2 * ⟪update 1 x i - update 1 x j,v x i + v x j⟫ +
        4 * residual x i j := by
  have h := balance_identity (x i - x j) (v x i) (v x j)
  rw [show x i - x j - (v x i - v x j) = update 1 x i - update 1 x j by
        unfold v; abel,
      show x i - x j - v x i = update 1 x i - x j by unfold v; abel] at h
  exact h

theorem exchange_sum (x : VectorProfile n d) (h : Fin n → ℝ) :
    (∑ i, ∑ j ∈ listeners 1 x i, exchange x h i j) =
    2 * ∑ i, ∑ j ∈ listeners 1 x i, direct x h i j := by
  have he (i j : Fin n) : exchange x h i j = direct x h i j + direct x h j i := by
    rw [exchange,direct,direct,← neg_sub (update 1 x i) (update 1 x j),
      inner_neg_left,add_comm (v x j),sub_mul]
    ring
  simp only [he,Finset.sum_add_distrib,← swap x (direct x h),two_mul]

theorem contact_balance (x : VectorProfile n d) (h : Fin n → ℝ) (hh : ∀ i, 0 ≤ h i) :
    (∑ i, h i * rowCost x i) - (∑ i, ∑ j ∈ listeners 1 x i, exchange x h i j) ≤
      ∑ i, (overlap (update 1 x) i - overlap x i) * h i := by
  rw [exchange_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (overlap_increase x i) (hh i))
  simp only [balance_pair,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    direct,residual_row,rowCost]
  exact le_of_eq (by ring)

#print axioms balance_pair
#print axioms exchange_sum
#print axioms contact_balance

end HK.Euclidean.HD
end
