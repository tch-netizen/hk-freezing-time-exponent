import Challenge
import HDRadial

/-! Two local consequences of the radial flux identity. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}

theorem center_work (x : VectorProfile n d) (k : Fin n) :
    mass x k * (∑ j ∈ listeners 1 x k, ‖x k - x j‖) ≤ work x 0 k := by
  let f := fun i j => if i ∈ block x k then ‖x i - x j‖ else 0
  have hb (i j : Fin n) : f i j + f j i ≤ contribution x 0 k i j := by
    by_cases hi : i ∈ block x k
    · have hi' := mem_block.mp hi
      by_cases hj : j ∈ block x k
      · have h := contrib_nn x 0 k i j
        simpa only [f, if_pos hi, if_pos hj, hi', mem_block.mp hj, sub_self, norm_zero,
          zero_add] using h
      · simp only [f, if_pos hi, if_neg hj, add_zero]
        unfold contribution field
        rw [hi', sub_self, show radial 0 (0 : EuclideanSpace ℝ (Fin d)) = 0 by simp [radial],
          zero_sub, ← neg_sub (x j) (x k), inner_neg_left, inner_neg_right,
          neg_neg, unit_self, norm_neg]
    · by_cases hj : j ∈ block x k
      · simp only [f, if_neg hi, if_pos hj, zero_add]
        unfold contribution field
        rw [mem_block.mp hj, sub_self,
          show radial 0 (0 : EuclideanSpace ℝ (Fin d)) = 0 by simp [radial],
          sub_zero, unit_self, norm_sub_rev (x k)]
      · simpa only [f, if_neg hi, if_neg hj, zero_add] using contrib_nn x 0 k i j
  have row (i : Fin n) : (∑ j ∈ listeners 1 x i, f i j) =
      if i ∈ block x k then ∑ j ∈ listeners 1 x k, ‖x k - x j‖ else 0 := by
    by_cases hi : i ∈ block x k
    · simp only [f, if_pos hi, same_row (mem_block.mp hi), mem_block.mp hi]
    · simp [f, hi]
  have hf : (∑ i, ∑ j ∈ listeners 1 x i, f i j) =
      mass x k * ∑ j ∈ listeners 1 x k, ‖x k - x j‖ := by
    simp only [row, ← Finset.sum_filter]
    simp [mass]
  have ht : (∑ i, ∑ j ∈ listeners 1 x i, (f i j + f j i)) ≤
      ∑ i, ∑ j ∈ listeners 1 x i, contribution x 0 k i j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
  simp only [Finset.sum_add_distrib, ← swap x f, hf, flux] at ht
  linarith only [ht]

theorem center_speed (x : VectorProfile n d) (k : Fin n) :
    mass x k ^ 2 * speed x k ≤ work x 0 k := by
  rw [sq, mul_assoc]
  refine le_trans ?_ (center_work x k)
  apply mul_le_mul_of_nonneg_left _ (mass_pos x k).le
  exact (mul_le_mul_of_nonneg_right (mass_deg x k) (speed_nn x k)).trans (force_length x k)

def exposed (x : VectorProfile n d) (i : Fin n) : Prop :=
  ∃ j ∈ listeners 1 x i, (1 : ℝ)/2 < ‖x i - x j‖

def outer (x : VectorProfile n d) (k : Fin n) : Finset (Fin n) := by
  classical
  exact (listeners 1 x k).filter (exposed x)

theorem mem_outer {x : VectorProfile n d} {k i : Fin n} :
    i ∈ outer x k ↔ i ∈ listeners 1 x k ∧ exposed x i := by
  classical
  exact Finset.mem_filter

private theorem field_local {x : VectorProfile n d} {k i : Fin n}
    (h : ‖x i - x k‖ ≤ 2) : field x 2 k i = (2 : ℝ)⁻¹ • (x i - x k) := by
  rw [field, radial, max_eq_left h]

theorem local_contrib {x : VectorProfile n d} {k i j : Fin n}
    (hi : i ∈ listeners 1 x k) (hj : j ∈ listeners 1 x i) :
    contribution x 2 k i j = (2 : ℝ)⁻¹ * ‖x i - x j‖ ^ 2 := by
  have hi' := mem_row.mp (mem_symm.mp hi)
  have hj' := mem_row.mp (mem_symm.mp hj)
  have h : ‖x j - x k‖ ≤ 2 := by
    have htri := dist_triangle (x j) (x i) (x k)
    simp only [dist_eq_norm] at htri
    linarith only [hi', hj', htri]
  rw [contribution, field_local (by linarith only [hi'] : ‖x i - x k‖ ≤ 2),
    field_local h, ← smul_sub, sub_sub_sub_cancel_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq]

theorem outer_bound (x : VectorProfile n d) (k : Fin n) :
    ((outer x k).card : ℝ) ≤ 16 * force x := by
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
  linarith only [ht, work_le x 2 k]

theorem equal_of_short {x : VectorProfile n d} (hm : noMerge x) {i j : Fin n}
    (hij : j ∈ listeners 1 x i) (hi : ¬ exposed x i) (hj : ¬ exposed x j) :
    x i = x j := by
  have sub {a b : Fin n} (hab : b ∈ listeners 1 x a) (ha : ¬ exposed x a) :
      listeners 1 x a ⊆ listeners 1 x b := by
    intro c hc
    have h (u) (hu : u ∈ listeners 1 x a) : ‖x a - x u‖ ≤ 1/2 :=
      le_of_not_gt fun h => ha ⟨u, hu, h⟩
    rw [mem_row]
    have htri := dist_triangle (x b) (x a) (x c)
    simp only [dist_eq_norm] at htri
    linarith only [h b hab, h c hc, norm_sub_rev (x b) (x a), htri]
  exact hm i j (same_update (Finset.Subset.antisymm
    (sub hij hi) (sub (mem_symm.mp hij) hj)))

theorem force_lower {x : VectorProfile n d} (hm : noMerge x) (hn : update 1 x ≠ x) :
    1 / 2 ≤ force x := by
  by_cases h : ∃ i, exposed x i
  · obtain ⟨i, j, hj, hlen⟩ := h
    refine le_trans ?_ ((center_work x i).trans (work_le x 0 i))
    refine hlen.le.trans ?_
    refine le_trans (Finset.single_le_sum (f := fun a => ‖x i - x a‖)
      (fun a _ => norm_nonneg _) hj) ?_
    exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => norm_nonneg _) (mass_one x i)
  · have hshort (i : Fin n) : ¬ exposed x i := fun he => h ⟨i, he⟩
    apply (hn _).elim
    funext i
    have hs := force_length x i
    rw [Finset.sum_eq_zero (fun j hj => by
      rw [equal_of_short hm hj (hshort i) (hshort j), sub_self, norm_zero])] at hs
    have hz : speed x i = 0 := le_antisymm
      (le_of_mul_le_mul_left (by simpa using hs) (deg_pos x i)) (speed_nn x i)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

#print axioms center_work
#print axioms outer_bound
#print axioms force_lower

end HK.Euclidean.HD
end
