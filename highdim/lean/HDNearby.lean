import Challenge
import HDLocal

/-! Count ordered contacts between different sites by the sum of local
radial works. A moving label must see an exposed label unless sites merge. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


def off (x : VectorProfile n d) (i j : Fin n) : ℝ := if j ∈ block x i then 0 else 1

def links (x : VectorProfile n d) : ℝ :=
  ∑ i, ∑ j ∈ listeners 1 x i, off x i j

theorem links_nn (x : VectorProfile n d) : 0 ≤ links x := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  unfold off
  split <;> simp

theorem outer_work (x : VectorProfile n d) (k : Fin n) :
    ((outer x k).card : ℝ) ≤ 16 * work x 2 k := by
  have hb (i : Fin n) (hi : i ∈ outer x k) :
      (1 : ℝ)/8 ≤ ∑ j ∈ listeners 1 x i, contribution x 2 k i j := by
    obtain ⟨hik,j,hj,hl⟩ := mem_outer.mp hi
    refine le_trans ?_ (Finset.single_le_sum (f := contribution x 2 k i)
      (fun a _ => contrib_nn x 2 k i a) hj)
    rw [local_contrib hik hj]
    nlinarith only [hl]
  have ht : (∑ _i ∈ outer x k, (1 : ℝ)/8) ≤ 2 * work x 2 k := by
    rw [← flux]
    refine (Finset.sum_le_sum hb).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => Finset.sum_nonneg fun j _ => contrib_nn x 2 k i j
  rw [Finset.sum_const, nsmul_eq_mul] at ht
  linarith only [ht]

theorem work_nn (x : VectorProfile n d) (k : Fin n) : 0 ≤ work x 2 k := by
  linarith only [outer_work x k, Nat.cast_nonneg (α := ℝ) (outer x k).card]

variable {x : VectorProfile n d}

theorem moving_work (hm : noMerge x) (i : Fin n) (hi : speed x i ≠ 0) :
    1 ≤ 16 * work x 2 i := by
  have h : (outer x i).Nonempty := by
    by_contra he
    have none (j : Fin n) (hj : j ∈ listeners 1 x i) : ¬ exposed x j :=
      fun e => he ⟨j,mem_outer.mpr ⟨hj,e⟩⟩
    have hb := force_length x i
    rw [Finset.sum_eq_zero fun j hj => by
      rw [equal_of_short hm hj (none _ (self_in x i)) (none _ hj), sub_self, norm_zero]] at hb
    exact hi (le_antisymm (le_of_mul_le_mul_left (by simpa using hb) (deg_pos x i))
      (speed_nn x i))
  exact le_trans (by exact_mod_cast Finset.card_pos.mpr h :
    (1:ℝ) ≤ ((outer x i).card : ℝ)) (outer_work x i)

theorem links_work (hm : noMerge x) :
    links x ≤ 32 * ∑ i, work x 2 i := by
  let f := fun i j => if j ∈ outer x i then (1:ℝ) else 0
  have nn (i j) : 0 ≤ f i j := by dsimp only [f]; split <;> simp
  have pair (i j) (hj : j ∈ listeners 1 x i) : off x i j ≤ f i j + f j i := by
    unfold off
    split
    · exact add_nonneg (nn ..) (nn ..)
    next h =>
      by_cases e : exposed x j
      · exact le_add_of_le_of_nonneg (le_of_eq (if_pos (mem_outer.mpr ⟨hj,e⟩)).symm)
          (nn _ _)
      have ei : exposed x i := by
        by_contra no
        exact h (mem_block.mpr (equal_of_short hm hj no e).symm)
      exact le_add_of_nonneg_of_le (nn _ _) (le_of_eq
        (if_pos (mem_outer.mpr ⟨mem_symm.mp hj,ei⟩)).symm)
  have row (i : Fin n) :
      (∑ j ∈ listeners 1 x i, f i j) = ((outer x i).card : ℝ) := by
    have h : (listeners 1 x i).filter (fun j => j ∈ outer x i) = outer x i := by
      ext j
      exact Finset.mem_filter.trans ⟨And.right, fun hj => ⟨(mem_outer.mp hj).1,hj⟩⟩
    simp only [f, ← Finset.sum_filter, h, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hs : links x ≤ ∑ i, ∑ j ∈ listeners 1 x i, (f i j + f j i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum (pair i)
  simp only [Finset.sum_add_distrib, ← swap x f, row] at hs
  have ha := Finset.sum_le_sum (s := Finset.univ) fun i _ => outer_work x i
  rw [← Finset.mul_sum] at ha
  linarith only [hs,ha]

#print axioms moving_work
#print axioms links_work

end HK.Euclidean.HD
end
