import Challenge
import HighDimChallenge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
One unit-radius round. The displacement v points from the new point to the
old one, so the Laplacian of x is degree times v. Multiplicities are per label.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}

/-- All labels at the same point. -/
def block (x : VectorProfile n d) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => x j = x i

def mass (x : VectorProfile n d) (i : Fin n) : ℝ := (block x i).card

def deg (x : VectorProfile n d) (i : Fin n) : ℝ := (listeners 1 x i).card

def v (x : VectorProfile n d) (i : Fin n) := x i - update 1 x i

def speed (x : VectorProfile n d) (i : Fin n) : ℝ := ‖v x i‖

def force (x : VectorProfile n d) : ℝ := ∑ i, deg x i * speed x i

def drift (x : VectorProfile n d) : ℝ := ∑ i, mass x i * speed x i

def excess (x : VectorProfile n d) : ℝ := ∑ i, (deg x i - mass x i) * speed x i

def moment (x : VectorProfile n d) : ℝ := ∑ i, mass x i ^ 3 * speed x i

def noMerge (x : VectorProfile n d) : Prop :=
  ∀ i j, update 1 x i = update 1 x j → x i = x j

theorem mem_block {x : VectorProfile n d} {i j : Fin n} :
    j ∈ block x i ↔ x j = x i := by
  classical
  simp [block]

theorem mem_row {x : VectorProfile n d} {i j : Fin n} :
    j ∈ listeners 1 x i ↔ ‖x i - x j‖ ≤ 1 := by
  simp [listeners, norm_sub_rev (x j) (x i)]

theorem mem_symm {x : VectorProfile n d} {i j : Fin n} :
    j ∈ listeners 1 x i ↔ i ∈ listeners 1 x j := by
  rw [mem_row, mem_row, norm_sub_rev]

theorem block_sub (x : VectorProfile n d) (i : Fin n) : block x i ⊆ listeners 1 x i := by
  intro j h
  rw [mem_row, mem_block.mp h, sub_self, norm_zero]
  exact zero_le_one

theorem self_in (x : VectorProfile n d) (i : Fin n) : i ∈ listeners 1 x i :=
  block_sub x i (mem_block.mpr rfl)

theorem same_row {x : VectorProfile n d} {i j : Fin n} (h : x i = x j) :
    listeners 1 x i = listeners 1 x j := by
  ext k
  rw [mem_row, mem_row, h]

theorem same_update {x : VectorProfile n d} {i j : Fin n}
    (h : listeners 1 x i = listeners 1 x j) : update 1 x i = update 1 x j := by
  simp only [update, h]

theorem same_v {x : VectorProfile n d} {i j : Fin n} (h : x i = x j) :
    v x i = v x j := by
  rw [v, v, h, same_update (same_row h)]

theorem mass_one (x : VectorProfile n d) (i : Fin n) : 1 ≤ mass x i := by
  change (1 : ℝ) ≤ ((block x i).card : ℝ)
  exact_mod_cast (Finset.card_pos.mpr ⟨i, mem_block.mpr rfl⟩ : 0 < (block x i).card)

theorem mass_pos (x : VectorProfile n d) (i : Fin n) : 0 < mass x i :=
  lt_of_lt_of_le zero_lt_one (mass_one x i)

theorem mass_deg (x : VectorProfile n d) (i : Fin n) : mass x i ≤ deg x i :=
  Nat.cast_le.mpr (Finset.card_le_card (block_sub x i))

theorem deg_pos (x : VectorProfile n d) (i : Fin n) : 0 < deg x i :=
  (mass_pos x i).trans_le (mass_deg x i)

theorem deg_le (x : VectorProfile n d) (i : Fin n) : deg x i ≤ (n : ℝ) := by
  exact Nat.cast_le.mpr (by simpa using Finset.card_le_univ (listeners 1 x i))

theorem mass_le (x : VectorProfile n d) (i : Fin n) : mass x i ≤ (n : ℝ) :=
  (mass_deg x i).trans (deg_le x i)

theorem mass_step (x : VectorProfile n d) (i : Fin n) :
    mass x i ≤ mass (update 1 x) i := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j h
  exact mem_block.mpr (same_update (same_row (mem_block.mp h)))

theorem speed_nn (x : VectorProfile n d) (i : Fin n) : 0 ≤ speed x i := norm_nonneg _

theorem drift_nn (x : VectorProfile n d) : 0 ≤ drift x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mass_pos x i).le (speed_nn x i)

theorem excess_nn (x : VectorProfile n d) : 0 ≤ excess x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (mass_deg x i)) (speed_nn x i)

theorem moment_nn (x : VectorProfile n d) : 0 ≤ moment x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (mass_pos x i).le _) (speed_nn x i)

theorem force_eq (x : VectorProfile n d) : force x = drift x + excess x := by
  simp only [excess, sub_mul, Finset.sum_sub_distrib, drift, force]
  ring

theorem force_nn (x : VectorProfile n d) : 0 ≤ force x := by
  rw [force_eq]
  exact add_nonneg (drift_nn x) (excess_nn x)

theorem row_update (x : VectorProfile n d) (i : Fin n) :
    deg x i • update 1 x i = ∑ j ∈ listeners 1 x i, x j := by
  change deg x i • ((deg x i)⁻¹ • ∑ j ∈ listeners 1 x i, x j) = _
  rw [smul_smul, mul_inv_cancel₀ (deg_pos x i).ne', one_smul]

theorem row_force (x : VectorProfile n d) (i : Fin n) :
    (∑ j ∈ listeners 1 x i, (x i - x j)) = deg x i • v x i := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    ← row_update, v, smul_sub]
  rfl

theorem force_length (x : VectorProfile n d) (i : Fin n) :
    deg x i * speed x i ≤ ∑ j ∈ listeners 1 x i, ‖x i - x j‖ := by
  have h := norm_sum_le (listeners 1 x i) (fun j => x i - x j)
  rwa [row_force, norm_smul, Real.norm_eq_abs, abs_of_pos (deg_pos x i)] at h

theorem speed_le (x : VectorProfile n d) (i : Fin n) : speed x i ≤ 1 := by
  apply le_of_mul_le_mul_left _ (deg_pos x i)
  refine (force_length x i).trans ?_
  calc
    _ ≤ ∑ _j ∈ listeners 1 x i, (1 : ℝ) := Finset.sum_le_sum fun _ h => mem_row.mp h
    _ = deg x i * 1 := by simp [deg]

theorem swap (x : VectorProfile n d) (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j ∈ listeners 1 x i, f i j) = ∑ i, ∑ j ∈ listeners 1 x i, f j i := by
  classical
  have row (g : Fin n → Fin n → ℝ) (i : Fin n) :
      (∑ j ∈ listeners 1 x i, g i j) =
        ∑ j, if j ∈ listeners 1 x i then g i j else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [show (∑ i, ∑ j ∈ listeners 1 x i, f i j) =
    ∑ i, ∑ j, if j ∈ listeners 1 x i then f i j else 0 from
      Finset.sum_congr rfl fun i _ => row f i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (∑ j ∈ listeners 1 x i, f j i) =
    ∑ j, if j ∈ listeners 1 x i then f j i else 0 from row (fun a b => f b a) i]
  exact Finset.sum_congr rfl fun j _ => if_congr mem_symm rfl rfl

#print axioms mass_step
#print axioms force_length
#print axioms swap

end HK.Euclidean.HD
end
