import Challenge
import HDKernel
import HDOverlap
import HDLocal

/-! Adding the quadratic part to the smoothed distance gives enough
work on all old edges to pay the cost of testing the change of weights. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


def action (x : VectorProfile n d) (u : VectorProfile n d) : ℝ :=
  ∑ i, deg x i * ⟪u i,v x i⟫

def tension (x u : VectorProfile n d) (i j : Fin n) : ℝ :=
  ⟪u i-u j,x i-x j⟫

def slopes (x b : VectorProfile n d) (z : EuclideanSpace ℝ (Fin d)) : VectorProfile n d :=
  fun i => slope (n:ℝ) (point x b i) z

theorem action_eq (x u : VectorProfile n d) :
    (∑ i, ∑ j ∈ listeners 1 x i, tension x u i j) = 2 * action x u := by
  let f := fun i j => ⟪u i,x i - x j⟫
  have h (i j : Fin n) : tension x u i j = f i j + f j i := by
    change ⟪_ - _, _⟫ = ⟪_, _⟫ + ⟪_, x j - x i⟫
    rw [inner_sub_left, ← neg_sub (x i) (x j), inner_neg_right, sub_eq_add_neg]
  have hsum : (∑ i, ∑ j ∈ listeners 1 x i, f i j) = action x u := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f]
    rw [← inner_sum,row_force,real_inner_smul_right]
  simp only [h,Finset.sum_add_distrib,← swap x f,hsum,two_mul]

theorem slope_pair {N : ℝ} (hN : 1 ≤ N) (a b z : EuclideanSpace ℝ (Fin d)) :
    2 * ‖a-b‖^2 ≤ ⟪slope N a z - slope N b z,a-b⟫ ∧
    ‖slope N a z - slope N b z‖^2 ≤ 4*N*⟪slope N a z - slope N b z,a-b⟫ := by
  have h₀ : 0 ≤ N := zero_le_one.trans hN
  let g := radial 2 (a-z) - radial 2 (b-z)
  have hg : 2 * ‖g‖^2 ≤ ⟪g,a-b⟫ := by
    have h := clip_cocoercive (a-z) (b-z)
    rw [sub_sub_sub_cancel_right] at h
    exact h
  have h : slope N a z - slope N b z = N • g + (2:ℝ) • (a-b) := by
    unfold slope g
    rw [add_sub_add_comm,← smul_sub,← smul_sub,sub_sub_sub_cancel_right]
  rw [h,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  constructor
  · exact le_add_of_nonneg_left (mul_nonneg h₀ ((by positivity : 0 ≤ 2*‖g‖^2).trans hg))
  have ht := norm_add_le (N • g) ((2:ℝ) • (a-b))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h₀,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  linarith only [sq_nonneg (N*‖g‖-2*‖a-b‖),mul_le_mul_of_nonneg_left hg (sq_nonneg N),
    mul_le_mul_of_nonneg_right hN (sq_nonneg ‖a-b‖),sq_nonneg (N*‖g‖)]

variable {x b : VectorProfile n d}

theorem frame_tension (hn : 1 ≤ (n:ℝ)) (hf : frame x b)
    (z : EuclideanSpace ℝ (Fin d)) {i j : Fin n} (hj : j ∈ listeners 1 x i) :
    2 * ‖x i-x j‖^2 ≤ tension x (slopes x b z) i j ∧
    ‖slopes x b z i-slopes x b z j‖^2 ≤ 4*(n:ℝ)*tension x (slopes x b z) i j := by
  have h := slope_pair hn (point x b i) (point x b j) z
  rw [point_edge hf hj] at h
  exact h

theorem strain_action (hn : 1 ≤ (n:ℝ)) (hf : frame x b) (z : EuclideanSpace ℝ (Fin d)) :
    strain x ≤ action x (slopes x b z) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := listeners 1 x i) fun j hj => (frame_tension hn hf z hj).1
  simp only [← Finset.mul_sum,action_eq] at h
  unfold strain
  linarith only [h]

theorem center_action (hn : 1 ≤ (n:ℝ)) (hf : frame x b) (k : Fin n) :
    ((outer x k).card:ℝ) * (n:ℝ) ≤ 16 * action x (slopes x b (point x b k)) := by
  have hb (i : Fin n) (hi : i ∈ outer x k) :
      (n:ℝ)/8 ≤ ∑ j ∈ listeners 1 x i, tension x (slopes x b (point x b k)) i j := by
    obtain ⟨hik,j,hj,hl⟩ := mem_outer.mp hi
    refine le_trans ?_ (Finset.single_le_sum (f := tension x (slopes x b (point x b k)) i)
      (fun a ha => (by positivity : 0 ≤ 2 * ‖x i-x a‖^2).trans
        (frame_tension hn hf _ ha).1) hj)
    have hi' := point_edge hf (mem_symm.mp hik)
    have hj' : point x b j - point x b k = x j - x k := by
      rw [point,point,← hf.2 i j hj,← hf.2 i k (mem_symm.mp hik),sub_sub_sub_cancel_right]
    have he : tension x (slopes x b (point x b k)) i j =
        (n:ℝ)*contribution x 2 k i j + 2*‖x i-x j‖^2 := by
      unfold tension slopes slope
      rw [hi',hj',add_sub_add_comm,← smul_sub,← smul_sub,sub_sub_sub_cancel_right,
        inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
      rfl
    rw [he,local_contrib hik hj]
    have hs : (1:ℝ)/4 ≤ ‖x i-x j‖^2 := by nlinarith only [hl]
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n),hs]
  have ht : (∑ _i ∈ outer x k, (n:ℝ)/8) ≤ 2 * action x (slopes x b (point x b k)) := by
    rw [← action_eq]
    refine (Finset.sum_le_sum hb).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => Finset.sum_nonneg fun j hj =>
        (by positivity : 0 ≤ 2 * ‖x i-x j‖^2).trans (frame_tension hn hf _ hj).1
  rw [Finset.sum_const,nsmul_eq_mul] at ht
  linarith only [ht]

#print axioms action_eq
#print axioms frame_tension
#print axioms strain_action
#print axioms center_action

end HK.Euclidean.HD
end
