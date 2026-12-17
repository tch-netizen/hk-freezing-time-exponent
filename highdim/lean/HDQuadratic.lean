import Challenge
import HDDefect

/-!
A single quadratic instead of the smoothed distance. Allow arbitrary
constant changes of origin provided they cancel on every contact.
The parameter B bounds the squared distance to the chosen origins.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}

def fits (x b : VectorProfile n d) (B : ℝ) : Prop :=
  (∀ i, ‖point x b i‖ ^ 2 ≤ B) ∧
  ∀ i j, j ∈ listeners 1 x i → b i = b j

def headroom (x b : VectorProfile n d) (B : ℝ) (i : Fin n) : ℝ := B - ‖point x b i‖^2

def ballCredit (x b : VectorProfile n d) (B : ℝ) : ℝ :=
  ∑ i, overlap x i * headroom x b B i

variable {x b : VectorProfile n d} {B : ℝ}

theorem fit_edge (hf : fits x b B) {i j : Fin n} (h : j ∈ listeners 1 x i) :
    point x b i - point x b j = x i - x j := by
  rw [point,point,hf.2 i j h,sub_sub_sub_cancel_right]

theorem fit_action (hf : fits x b B) :
    2 * action x (point x b) = strain x := by
  rw [← action_eq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  rw [tension,fit_edge hf hj,real_inner_self_eq_norm_sq]

theorem fit_discount (hf : fits x b B) {i j : Fin n} (hj : j ∈ listeners 1 x i) :
    discount x (point x b) i j + discount x (point x b) j i ≤
      ‖x i-x j‖^2 / 4 + 2 * B * ‖v x i + v x j‖^2 + 2 * speed x i^2 := by
  let p := point x b
  have hs : ⟪p j, v x i + v x j⟫ ≤ 1/8 + 2 * B * ‖v x i + v x j‖^2 := by
    have hb : ‖p j‖^2 ≤ B := hf.1 j
    linarith only [inner_upper (p j) (v x i + v x j),
      sq_nonneg (1 - 4*‖p j‖*‖v x i + v x j‖),
      mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v x i + v x j‖)]
  have hh : ⟪p i - p j, v x i⟫ ≤ 1/8 + 2 * speed x i ^ 2 := by
    have he : ‖p i - p j‖ ≤ 1 := by rw [show p i - p j = _ from fit_edge hf hj]; exact mem_row.mp hj
    have hl := (inner_upper _ (v x i)).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    unfold speed
    linarith only [hl,sq_nonneg (1-4*‖v x i‖)]
  rw [inner_add_right] at hs
  rw [inner_sub_left] at hh
  have ht : ⟪p i,v x i⟫+⟪p j,v x j⟫ ≤
      1/4 + (2 * B * ‖v x i + v x j‖^2 + 2 * speed x i^2) := by
    linarith only [hs,hh]
  have hB := (sq_nonneg _).trans (hf.1 i)
  have h₁ : 0 ≤ 2 * B * ‖v x i + v x j‖^2 + 2 * speed x i^2 := by positivity
  have hr : ‖x i-x j‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (mem_row.mp hj) 2
  rw [discount,discount,norm_sub_rev (x j) (x i)]
  dsimp only [p] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg ‖x i-x j‖),
    mul_le_mul_of_nonneg_right hr h₁]

theorem fit_work (hf : fits x b B) (hB : 0 ≤ B) :
    3/4 * strain x - 2 * (B + (n:ℝ)) * loss x ≤
      2 * ∑ i, overlap x i * ⟪point x b i, v x i⟫ := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := listeners 1 x i) fun j hj => fit_discount hf hj
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,
    ← swap x (discount x (point x b)),discount_sum] at h
  have hd := mul_le_mul_of_nonneg_left (drop x) hB
  have ha := fit_action hf
  unfold strain at *
  unfold rowCost at hd
  linarith only [h,hd,ha,edge_square x]

theorem fit_motion (hf : fits x b B) (hB : 0 ≤ B) :
    3/4 * strain x - (2 * B + 3 * (n:ℝ)) * loss x ≤
      ∑ i, overlap x i * (headroom (update 1 x) b B i - headroom x b B i) := by
  have hl (i : Fin n) : 2 * (overlap x i * ⟪point x b i,v x i⟫) -
      (n:ℝ) * speed x i ^ 2 ≤ overlap x i * (headroom (update 1 x) b B i - headroom x b B i) := by
    have he : point (update 1 x) b i = point x b i - v x i := by
      rw [← point_move x b i,sub_sub_cancel]
    rw [headroom,headroom,he,norm_sub_sq_real]
    unfold speed
    linarith only [mul_le_mul_of_nonneg_right (overlap_le x i) (sq_nonneg ‖v x i‖)]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at ht
  linarith only [ht,fit_work hf hB,
    mul_le_mul_of_nonneg_left (square_speeds x) (Nat.cast_nonneg (α := ℝ) n)]

#print axioms fit_action
#print axioms fit_discount
#print axioms fit_motion

end HK.Euclidean.HD
end
