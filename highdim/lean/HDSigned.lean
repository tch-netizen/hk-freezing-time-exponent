import Challenge
import HDClip
import HDNearby
import HDEnergy

/-!
Compare the two radial works *with signs*. On an unequal edge the
sum of the two displacements is controlled by the energy drop, while
the difference is paired with a difference of radial fields.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


def lightWork (x : VectorProfile n d) (k : Fin n) : ℝ :=
  ∑ i, mass x i * ⟪field x 2 k i, v x i⟫

def outsideWork (x : VectorProfile n d) (k i j : Fin n) : ℝ :=
  if j ∈ block x i then 0 else ⟪field x 2 k i, v x i⟫

theorem light_le (x : VectorProfile n d) (k : Fin n) : lightWork x k ≤ drift x := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (mass_pos x i).le
  exact (inner_upper _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (radial_le _ _))

theorem outside_sum (x : VectorProfile n d) (k : Fin n) :
    (∑ i, ∑ j ∈ listeners 1 x i, outsideWork x k i j) =
      work x 2 k - lightWork x k := by
  unfold work lightWork
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (listeners 1 x i).filter (fun j => j ∈ block x i) = block x i := by
    ext j
    exact Finset.mem_filter.trans ⟨And.right, fun hj => ⟨block_sub x i hj,hj⟩⟩
  let t := ⟪field x 2 k i, v x i⟫
  have e (j : Fin n) : outsideWork x k i j = t - if j ∈ block x i then t else 0 := by
    unfold outsideWork
    split <;> simp [t]
  simp only [e, Finset.sum_sub_distrib, ← Finset.sum_filter, h, Finset.sum_const,
    nsmul_eq_mul, deg, mass, t]

theorem signed_edge {K : ℝ} (hK : 0 < K) (x : VectorProfile n d) (k i j : Fin n) :
    2 * K * (outsideWork x k i j + outsideWork x k j i) ≤
      off x i j + K^2 * ‖v x i + v x j‖^2 + K/2 * contribution x 2 k i j +
        K/2 * speed x i ^ 2 + K/2 * speed x j ^ 2 := by
  by_cases hij : j ∈ block x i
  · have hji := mem_block.mpr (mem_block.mp hij).symm
    rw [outsideWork, outsideWork, off, if_pos hij, if_pos hji, if_pos hij, add_zero, mul_zero]
    have := contrib_nn x 2 k i j
    positivity
  have hji : i ∉ block x j := fun h => hij (mem_block.mpr (mem_block.mp h).symm)
  rw [outsideWork, outsideWork, off, if_neg hij, if_neg hji, if_neg hij]
  let p := field x 2 k i
  let r := field x 2 k j
  let a := v x i
  let b := v x j
  have h₁ : K * ⟪p+r,a+b⟫ ≤ 1 + K^2 * ‖a+b‖^2 := by
    have ht : ‖p+r‖ ≤ 2 := by
      linarith only [norm_add_le p r, show ‖p‖ ≤ 1 from radial_le _ _,
        show ‖r‖ ≤ 1 from radial_le _ _]
    have h := (inner_upper (p+r) (a+b)).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    nlinarith only [mul_le_mul_of_nonneg_left h hK.le, sq_nonneg (1-K*‖a+b‖)]
  have h₂ : ⟪p-r,a-b⟫ ≤ contribution x 2 k i j / 2 + ‖a‖^2/2 + ‖b‖^2/2 := by
    have hc : 2 * ‖p-r‖^2 ≤ contribution x 2 k i j := by
      have h := clip_cocoercive (x i - x k) (x j - x k)
      rw [sub_sub_sub_cancel_right] at h
      exact h
    have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
    nlinarith only [inner_upper (p-r) (a-b), hc, ht, sq_nonneg (‖a‖-‖b‖),
      sq_nonneg (2*‖p-r‖ - ‖a-b‖)]
  change 2 * K * (⟪p,a⟫ + ⟪r,b⟫) ≤
    1 + K^2 * ‖a+b‖^2 + K/2 * contribution x 2 k i j + K/2 * ‖a‖^2 + K/2 * ‖b‖^2
  simp only [inner_add_left, inner_add_right] at h₁
  simp only [inner_sub_left, inner_sub_right] at h₂
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hK.le]

theorem edge_square (x : VectorProfile n d) :
    (∑ i, ∑ _j ∈ listeners 1 x i, speed x i ^ 2) ≤ (n:ℝ) * loss x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (square_speeds x) (Nat.cast_nonneg n))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (deg_le x i) (sq_nonneg _)

theorem signed_work {K : ℝ} (hK : 0 < K) (x : VectorProfile n d) (k : Fin n) :
    K * work x 2 k ≤ 2 * K * lightWork x k + links x +
      (K^2 + K * (n:ℝ)) * loss x := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := listeners 1 x i) fun j _ => signed_edge hK x k i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← swap x (outsideWork x k),
    outside_sum, flux, ← swap x (fun i _ => speed x i ^ 2)] at hs
  have h1 := mul_le_mul_of_nonneg_left (drop x) (sq_nonneg K)
  have h2 := mul_le_mul_of_nonneg_left (edge_square x) hK.le
  have h3 := mul_nonneg hK.le (work_nn x k)
  have h4 := add_nonneg (links_nn x)
    (mul_nonneg (add_nonneg (sq_nonneg K) (mul_nonneg hK.le (Nat.cast_nonneg n))) (loss_nn x))
  unfold links rowCost at *
  linarith only [hs,h1,h2,h3,h4]

#print axioms outside_sum
#print axioms signed_edge
#print axioms signed_work

end HK.Euclidean.HD
end
