import Challenge
import HDQuadratic

/-! Test the signed overlap balance by the available squared radius. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}

variable {x b : VectorProfile n d} {B : ℝ}

theorem headroom_diff (hf : fits x b B) (i j : Fin n) :
    |headroom x b B i - headroom x b B j| ≤ 2 * Real.sqrt B * ‖point x b i - point x b j‖ := by
  have h (k : Fin n) : ‖point x b k‖ ≤ Real.sqrt B := by
    simpa only [Real.sqrt_sq (norm_nonneg (point x b k))] using Real.sqrt_le_sqrt (hf.1 k)
  have he : headroom x b B i - headroom x b B j =
      -⟪point x b i + point x b j, point x b i - point x b j⟫ := by
    rw [headroom,headroom,inner_add_left,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm (point x b i) (point x b j)]
    ring
  rw [he,abs_neg]
  apply (abs_real_inner_le_norm _ _).trans
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith only [h i,h j]))
    (norm_nonneg _)

theorem fit_exchange_edge (hf : fits x b B) (hg : fits (update 1 x) b B) (hB : 0 ≤ B)
    {i j : Fin n} (hj : j ∈ listeners 1 x i) :
    exchange x (headroom (update 1 x) b B) i j ≤
      ‖x i-x j‖^2 / 4 + (speed x i^2 + speed x j^2) / 2 +
        72 * B * ‖v x i + v x j‖^2 := by
  let r := update 1 x i - update 1 x j
  let w := v x i + v x j
  have hl := headroom_diff hg i j
  rw [point,point,hf.2 i j hj, sub_sub_sub_cancel_right] at hl
  have he : exchange x (headroom (update 1 x) b B) i j ≤
      2 * Real.sqrt B * ‖r‖ * (‖r‖ * ‖w‖) := by
    apply (le_abs_self _).trans
    rw [exchange,abs_mul]
    exact mul_le_mul hl (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
  obtain ⟨hr,hr₂⟩ := edge_after x hj
  change ‖r‖ ≤ 3 at hr
  change ‖r‖^2 ≤ _ at hr₂
  have hs := sq_nonneg (‖r‖ - 24 * (Real.sqrt B * ‖w‖))
  have hw : (Real.sqrt B * ‖w‖)^2 = B * ‖w‖^2 := by rw [mul_pow,Real.sq_sqrt hB]
  change _ ≤ _ + 72 * B * ‖w‖^2
  linarith only [he,hr₂,hs,hw,mul_le_mul_of_nonneg_right hr
    (show 0 ≤ Real.sqrt B * ‖r‖ * ‖w‖ by positivity)]

theorem fit_exchange (hf : fits x b B) (hg : fits (update 1 x) b B) (hB : 0 ≤ B) :
    -(strain x / 4 + (72 * B + n) * loss x) ≤
      ∑ i, (overlap (update 1 x) i - overlap x i) * headroom (update 1 x) b B i := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := listeners 1 x i) fun j hj => fit_exchange_edge hf hg hB hj
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,
    ← swap x (fun i _ => speed x i ^ 2)] at he
  have hh (i : Fin n) : 0 ≤ headroom (update 1 x) b B i := sub_nonneg.mpr (hg.1 i)
  have hh₁ : 0 ≤ ∑ i, headroom (update 1 x) b B i * rowCost x i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hh i) (cost_nn x i)
  apply le_trans _ (contact_balance x _ hh)
  have hd := mul_le_mul_of_nonneg_left (drop x) hB
  unfold rowCost at hd
  unfold strain
  linarith only [he,hd,hh₁,edge_square x]

theorem ballCredit_step (hf : fits x b B) (hg : fits (update 1 x) b B) (hB : 0 ≤ B) :
    strain x / 2 ≤ ballCredit (update 1 x) b B - ballCredit x b B + (74*B + 4*n) * loss x := by
  have h₁ := fit_motion hf hB
  have h₂ := fit_exchange hf hg hB
  simp only [mul_sub,Finset.sum_sub_distrib] at h₁
  simp only [sub_mul,Finset.sum_sub_distrib] at h₂
  unfold ballCredit
  linarith only [h₁,h₂]

#print axioms headroom_diff
#print axioms fit_exchange
#print axioms ballCredit_step

end HK.Euclidean.HD
end
