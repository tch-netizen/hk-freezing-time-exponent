import Challenge
import HDBalance
import HDSigned

/-! Test the change of contact weights with a Lipschitz function on
the new positions. The cost is small relative to the old edge strain. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


theorem edge_after (x : VectorProfile n d) {i j : Fin n} (h : j ∈ listeners 1 x i) :
    ‖update 1 x i - update 1 x j‖ ≤ 3 ∧
    ‖update 1 x i - update 1 x j‖^2 ≤
      2*‖x i - x j‖^2 + 4*(speed x i ^ 2 + speed x j ^ 2) := by
  have h₀ : ‖update 1 x i - update 1 x j‖ ≤ ‖x i - x j‖ + (speed x i + speed x j) := by
    rw [show update 1 x i - update 1 x j = x i - x j - (v x i - v x j) by unfold v; abel]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  constructor
  · linarith only [h₀,mem_row.mp h,speed_le x i,speed_le x j]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h₀ 2,
    sq_nonneg (‖x i - x j‖ - (speed x i + speed x j)),sq_nonneg (speed x i-speed x j)]

theorem exchange_pair (x : VectorProfile n d) (h : Fin n → ℝ) {i j : Fin n}
    (e : j ∈ listeners 1 x i)
    (hl : |h i-h j| ≤ 9 * (n:ℝ) * ‖update 1 x i - update 1 x j‖) :
    exchange x h i j ≤
      (1/16) * ‖x i - x j‖^2 + (1/8) * (speed x i ^ 2 + speed x j ^ 2) +
        6000 * (n:ℝ)^2 * ‖v x i + v x j‖^2 := by
  let r := update 1 x i - update 1 x j
  let w := v x i + v x j
  have hs : exchange x h i j ≤ 9 * (n:ℝ) * ‖r‖ * (‖r‖*‖w‖) := by
    apply (le_abs_self _).trans
    rw [exchange,abs_mul]
    exact mul_le_mul hl (abs_real_inner_le_norm r w) (abs_nonneg _) (by positivity)
  obtain ⟨h₁,h₂⟩ := edge_after x e
  change ‖r‖ ≤ 3 at h₁
  change ‖r‖^2 ≤ _ at h₂
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
    (sq_nonneg ((n:ℝ)*‖w‖))
  change _ ≤ _ + 6000 * (n:ℝ)^2 * ‖w‖^2
  linarith only [hs,h₂,h₃,sq_nonneg (‖r‖ - 144*(n:ℝ)*‖r‖*‖w‖),
    sq_nonneg ((n:ℝ)*‖w‖)]

theorem exchange_bound (hn : 1 ≤ (n:ℝ)) (x : VectorProfile n d) (h : Fin n → ℝ)
    (hl : ∀ i j, j ∈ listeners 1 x i →
      |h i-h j| ≤ 9 * (n:ℝ) * ‖update 1 x i - update 1 x j‖) :
    (∑ i, ∑ j ∈ listeners 1 x i, exchange x h i j) ≤
      strain x / 16 + 6001 * (n:ℝ)^2 * loss x := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := listeners 1 x i) fun j hj => exchange_pair x h hj (hl i j hj)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← swap x (fun i _ => speed x i ^ 2)] at he
  have hd := mul_le_mul_of_nonneg_left (drop x) (sq_nonneg (n:ℝ))
  have hf := mul_le_mul_of_nonneg_left hn (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (loss_nn x))
  unfold strain rowCost at *
  linarith only [he,hd,hf,edge_square x,mul_nonneg (sq_nonneg (n:ℝ)) (loss_nn x)]

theorem transport (hn : 1 ≤ (n:ℝ)) (x : VectorProfile n d) (h : Fin n → ℝ)
    (hh : ∀ i, 0 ≤ h i) (hl : ∀ i j, j ∈ listeners 1 x i →
      |h i-h j| ≤ 9 * (n:ℝ) * ‖update 1 x i - update 1 x j‖) :
    -(strain x / 16 + 6001 * (n:ℝ)^2 * loss x) ≤
      ∑ i, (overlap (update 1 x) i - overlap x i) * h i := by
  have hp : 0 ≤ ∑ i, h i * rowCost x i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hh i) (cost_nn x i)
  linarith only [hp,exchange_bound hn x h hl,contact_balance x h hh]

#print axioms exchange_pair
#print axioms exchange_bound
#print axioms transport

end HK.Euclidean.HD
end
