import Challenge
import HDRate

/-! The sum of the continuous weights equals the complement of the
truncated energy. In a fixed profile it counts coincident ordered pairs. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}

def volume (x : VectorProfile n d) : ℝ := ∑ i, overlap x i

theorem volume_energy (x : VectorProfile n d) :
    volume x = (n:ℝ)^2 - energy x := by
  simp only [volume, overlap, energy, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq]

theorem volume_step (x : VectorProfile n d) :
    volume (update 1 x) = volume x + loss x := by
  rw [volume_energy, volume_energy, loss]
  ring

theorem volume_nn (x : VectorProfile n d) : 0 ≤ volume x :=
  Finset.sum_nonneg fun i _ => overlap_nn x i

theorem volume_small (x : VectorProfile n d) : volume x ≤ (n:ℝ)^2 := overlap_total x

theorem volume_mono (x : VectorProfile n d) : Monotone (fun t => volume (orbit 1 x t)) := by
  apply monotone_nat_of_le_succ
  intro t
  dsimp only
  rw [orbit, volume_step]
  exact le_add_of_nonneg_right (loss_nn _)

theorem fixed_blocks {x : VectorProfile n d} (h : update 1 x = x) :
    ∀ i, listeners 1 x i = block x i := by
  intro i
  ext j
  refine ⟨fun hj => ?_,fun hj => block_sub x i hj⟩
  have hs := center_work x i
  have hz : work x 0 i = 0 := by simp [work, v, h]
  rw [hz] at hs
  have hj₁ := Finset.single_le_sum (f := fun k => ‖x i - x k‖) (fun _ _ => norm_nonneg _) hj
  exact mem_block.mpr (sub_eq_zero.mp (norm_le_zero_iff.mp (hj₁.trans
    (nonpos_of_mul_nonpos_right hs (mass_pos x i))))).symm

theorem volume_fixed {x : VectorProfile n d} (h : update 1 x = x) :
    volume x = ∑ i, mass x i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [overlap_row, fixed_blocks h]
  have he (j : Fin n) (hj : j ∈ block x i) : 1 - ‖x i - x j‖^2 = 1 := by
    simp [mem_block.mp hj]
  rw [Finset.sum_congr rfl he]
  simp [mass]

theorem pair_volume (x b : VectorProfile n d) :
    paired x x b ≤ 32*(n:ℝ)^2 * volume x ^ 2 := by
  have h (i : Fin n) :
      testValue x b (point x b i) ≤ volume x * (32*(n:ℝ)^2) := by
    unfold testValue volume
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (kernel_le (Nat.cast_nonneg _) _ _) (overlap_nn x j)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (overlap_nn x i)
  rw [← Finset.sum_mul] at hs
  change paired x x b ≤ volume x * (volume x * (32*(n:ℝ)^2)) at hs
  exact hs.trans_eq (by ring)

#print axioms volume_step
#print axioms volume_mono
#print axioms volume_fixed
#print axioms pair_volume

end HK.Euclidean.HD
end
