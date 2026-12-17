import Challenge
import HDEnergy

/-! Continuous contact weight. Far labels contribute zero, exactly
coincident ones contribute one, and every other contribution is in between. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


def overlap (x : VectorProfile n d) (i : Fin n) : ℝ :=
  ∑ j, (1 - min (‖x i - x j‖^2) 1)

def strain (x : VectorProfile n d) : ℝ :=
  ∑ i, ∑ j ∈ listeners 1 x i, ‖x i - x j‖^2

theorem strain_nn (x : VectorProfile n d) : 0 ≤ strain x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_overlap (x : VectorProfile n d) (i : Fin n) : mass x i ≤ overlap x i := by
  have h (j) (hj : j ∈ block x i) : 1 - min (‖x i - x j‖^2) 1 = 1 := by
    simp [mem_block.mp hj]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := fun j =>
    1 - min (‖x i - x j‖^2) 1) (Finset.subset_univ (block x i))
      fun j _ _ => sub_nonneg.mpr (min_le_right _ _))
  rw [Finset.sum_congr rfl h]
  simp [mass]

theorem overlap_nn (x : VectorProfile n d) (i : Fin n) : 0 ≤ overlap x i :=
  (mass_pos x i).le.trans (mass_overlap x i)

theorem overlap_le (x : VectorProfile n d) (i : Fin n) : overlap x i ≤ n := by
  calc
    _ ≤ ∑ _j : Fin n, (1:ℝ) := Finset.sum_le_sum fun j _ =>
      sub_le_self _ (le_min (sq_nonneg _) zero_le_one)
    _ = _ := by simp

theorem overlap_total (x : VectorProfile n d) : (∑ i, overlap x i) ≤ (n:ℝ)^2 := by
  calc
    _ ≤ ∑ _i : Fin n, (n:ℝ) := Finset.sum_le_sum fun i _ => overlap_le x i
    _ = _ := by simp [sq]

theorem overlap_row (x : VectorProfile n d) (i : Fin n) :
    overlap x i = ∑ j ∈ listeners 1 x i, (1 - ‖x i - x j‖^2) := by
  rw [overlap,listeners,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_sub_rev (x j) (x i)]
  split
  next h =>
    rw [min_eq_left (by simpa using pow_le_pow_left₀ (norm_nonneg _) h 2)]
  next h =>
    rw [min_eq_right (by simpa using pow_le_pow_left₀ zero_le_one (le_of_not_ge h) 2),sub_self]

theorem overlap_defect (x : VectorProfile n d) (i : Fin n) :
    deg x i - overlap x i = ∑ j ∈ listeners 1 x i, ‖x i - x j‖^2 := by
  rw [overlap_row,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,deg]
  ring

theorem overlap_increase (x : VectorProfile n d) (i : Fin n) :
    (∑ j ∈ listeners 1 x i, (‖x i - x j‖^2 -
      ‖update 1 x i - update 1 x j‖^2)) ≤ overlap (update 1 x) i - overlap x i := by
  rw [le_sub_iff_add_le,overlap_row x,← Finset.sum_add_distrib]
  let g := fun j => 1 - min (‖update 1 x i - update 1 x j‖^2) 1
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := g)
    (Finset.subset_univ (listeners 1 x i)) fun _ _ _ => sub_nonneg.mpr (min_le_right _ _))
  refine Finset.sum_le_sum fun j _ => ?_
  dsimp [g]
  linarith only [min_le_left (‖update 1 x i - update 1 x j‖^2) 1]

#print axioms mass_overlap
#print axioms overlap_defect
#print axioms overlap_increase

end HK.Euclidean.HD
end
