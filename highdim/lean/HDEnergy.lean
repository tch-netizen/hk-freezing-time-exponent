import Challenge
import HDBase

/-! Signless energy drop with old contacts, including all coincident copies. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}

def energy (x : VectorProfile n d) : ℝ :=
  ∑ i, ∑ j, min (‖x i - x j‖ ^ 2) 1

def loss (x : VectorProfile n d) : ℝ := energy x - energy (update 1 x)

def rowCost (x : VectorProfile n d) (i : Fin n) : ℝ :=
  ∑ j ∈ listeners 1 x i, ‖v x i + v x j‖ ^ 2

theorem energy_nn (x : VectorProfile n d) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_min (sq_nonneg _) zero_le_one

theorem energy_le (x : VectorProfile n d) : energy x ≤ (n : ℝ)^2 := by
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => min_le_right _ _
    _ = _ := by simp [sq]

theorem cost_nn (x : VectorProfile n d) (i : Fin n) : 0 ≤ rowCost x i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem old_contacts (x : VectorProfile n d) :
    (∑ i, ∑ j ∈ listeners 1 x i,
      (‖x i - x j‖^2 - ‖update 1 x i - update 1 x j‖^2)) ≤ loss x := by
  unfold loss energy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib, listeners, Finset.sum_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_sub_rev (x j)]
  split
  next h =>
    have he : ‖x i - x j‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [min_eq_left he]
    exact sub_le_sub_left (min_le_left _ _) _
  next h =>
    have he : 1 ≤ ‖x i - x j‖^2 := by
      simpa using pow_le_pow_left₀ zero_le_one (le_of_not_ge h) 2
    rw [min_eq_right he]
    exact sub_nonneg.mpr (min_le_right _ _)

private theorem identity_pair (a b c : EuclideanSpace ℝ (Fin d)) :
    ‖a‖^2 - ‖a - (b - c)‖^2 =
      ‖b + c‖^2 + 2 * ⟪b, a - b⟫ + 2 * ⟪c, -a - c⟫ := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_add_sq_real, inner_sub_right,
    inner_sub_right, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm a b, real_inner_comm a c]
  ring

theorem drop (x : VectorProfile n d) : (∑ i, rowCost x i) ≤ loss x := by
  let f := fun i j => 2 * ⟪v x i, update 1 x i - x j⟫
  have hz : (∑ i, ∑ j ∈ listeners 1 x i, f i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    dsimp only [f]
    rw [← Finset.mul_sum, ← inner_sum, Finset.sum_sub_distrib,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    change 2 * ⟪v x i, deg x i • update 1 x i - ∑ j ∈ listeners 1 x i, x j⟫ = 0
    rw [row_update, sub_self, inner_zero_right, mul_zero]
  have hz' := (swap x f).symm.trans hz
  have pair (i j : Fin n) :
      ‖x i - x j‖^2 - ‖update 1 x i - update 1 x j‖^2 =
        ‖v x i + v x j‖^2 + f i j + f j i := by
    have h := identity_pair (x i - x j) (v x i) (v x j)
    rw [show x i - x j - (v x i - v x j) = update 1 x i - update 1 x j by
            unfold v; abel,
        show x i - x j - v x i = update 1 x i - x j by unfold v; abel,
        show -(x i - x j) - v x j = update 1 x j - x i by unfold v; abel] at h
    exact h
  have hd := old_contacts x
  simp only [pair, Finset.sum_add_distrib, hz, hz', add_zero] at hd
  exact hd

theorem loss_nn (x : VectorProfile n d) : 0 ≤ loss x :=
  le_trans (Finset.sum_nonneg fun i _ => cost_nn x i) (drop x)

theorem block_cost (x : VectorProfile n d) (i : Fin n) :
    mass x i * speed x i ^ 2 ≤ rowCost x i := by
  calc
    _ = ∑ _j ∈ block x i, speed x i ^ 2 := by simp [mass]
    _ ≤ ∑ j ∈ block x i, ‖v x i + v x j‖ ^ 2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [same_v (mem_block.mp hj), ← two_smul ℝ, norm_smul]
      simp only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2), speed]
      nlinarith [sq_nonneg ‖v x i‖]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (block_sub x i) fun _ _ _ => sq_nonneg _

theorem dissipation (x : VectorProfile n d) :
    (∑ i, mass x i * speed x i ^ 2) ≤ loss x :=
  (Finset.sum_le_sum fun i _ => block_cost x i).trans (drop x)

theorem square_speeds (x : VectorProfile n d) :
    (∑ i, speed x i ^ 2) ≤ loss x := by
  refine le_trans ?_ (dissipation x)
  exact Finset.sum_le_sum fun i _ =>
    le_mul_of_one_le_left (sq_nonneg _) (mass_one x i)

theorem count_sq {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

theorem weighted_sq {ι : Type} (s : Finset ι) (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i)^2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * a i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * a i)
  simpa only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hw _)] using h

theorem mass_total (x : VectorProfile n d) : (∑ i, mass x i) ≤ (n : ℝ)^2 := by
  calc
    _ ≤ ∑ _i : Fin n, (n : ℝ) := Finset.sum_le_sum fun i _ => mass_le x i
    _ = _ := by simp [sq]

theorem drift_sq (x : VectorProfile n d) : drift x ^ 2 ≤ (n : ℝ)^2 * loss x :=
  (weighted_sq Finset.univ (mass x) (speed x) (fun i => (mass_pos x i).le)).trans
    (mul_le_mul (mass_total x) (dissipation x)
      (Finset.sum_nonneg fun i _ => mul_nonneg (mass_pos x i).le (sq_nonneg _)) (sq_nonneg _))

#print axioms drop
#print axioms square_speeds
#print axioms drift_sq

end HK.Euclidean.HD
end
