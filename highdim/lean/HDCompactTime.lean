import Challenge
import HDStrain
import HDScale

/-! Initial clouds of squared radius at most n. One may first
separate groups by empty projected strips and center each separately. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}

theorem preserve_radius {x b : VectorProfile n d} {B : ℝ} (hf : fits x b B)
    (i : Fin n) : ‖point (update 1 x) b i‖^2 ≤ B := by
  have hB := (sq_nonneg _).trans (hf.1 i)
  have he : deg x i • point (update 1 x) b i =
      ∑ j ∈ listeners 1 x i, point x b j := by
    have hh (j : Fin n) (hj : j ∈ listeners 1 x i) : point x b j = x j - b i := by
      rw [point,hf.2 i j hj]
    rw [Finset.sum_congr rfl hh,Finset.sum_sub_distrib,Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ,point,smul_sub,row_update]
    rfl
  have hl : ‖point (update 1 x) b i‖ ≤ Real.sqrt B := by
    apply le_of_mul_le_mul_left _ (deg_pos x i)
    have h := norm_sum_le (listeners 1 x i) (point x b)
    rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos (deg_pos x i)] at h
    refine h.trans ?_
    calc
      _ ≤ ∑ _j ∈ listeners 1 x i, Real.sqrt B := by
        refine Finset.sum_le_sum fun j _ => ?_
        simpa only [Real.sqrt_sq (norm_nonneg (point x b j))] using Real.sqrt_le_sqrt (hf.1 j)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; rfl
  exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq (Real.sq_sqrt hB)

theorem fits_orbit {x b : VectorProfile n d} {B : ℝ}
    (hx : ∀ i, ‖point x b i‖^2 ≤ B)
    (hc : ∀ i j, j ∈ cell x i → b i = b j) (t : ℕ) :
    fits (orbit 1 x t) b B := by
  induction t with
  | zero => exact ⟨hx,fun i j h => hc i j (cell_contact x 0 h)⟩
  | succ t ih =>
    exact ⟨preserve_radius ih,fun i j h => hc i j (cell_contact x (t+1) h)⟩

theorem compact_time (hn : 0 < n) (x b : VectorProfile n d)
    (hx : ∀ i, ‖point x b i‖^2 ≤ (n:ℝ))
    (hc : ∀ i j, j ∈ cell x i → b i = b j) (T : ℕ)
    (h : ∀ t, t < T → ¬ fixed 1 x t) : (T:ℝ) ≤ 633*(n:ℝ)^3 := by
  have h₀ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs := radius_budget (Nat.cast_nonneg n) (fits_orbit hx hc) T h
  linarith only [hs, mul_le_mul_of_nonneg_left (volume_small (orbit 1 x T))
    (Nat.cast_nonneg (α := ℝ) n),pow_le_pow_right₀ h₀ (by decide : 1 ≤ 3)]

theorem ball_first (hn : 0 < n) {R : ℝ} (hR : 0 < R) (x : VectorProfile n d)
    (z : EuclideanSpace ℝ (Fin d)) (hz : ∀ i, ‖x i-z‖^2 ≤ (n:ℝ) * R^2) :
    ∃ T : ℕ, first R x T ∧ (T:ℝ) ≤ 633*(n:ℝ)^3 := by
  have hh (i : Fin n) : ‖point (rescale R x) (fun _ => R⁻¹ • z) i‖^2 ≤ (n:ℝ) := by
    simp only [point,rescale,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),
      mul_pow,inv_pow,inv_mul_le_iff₀ (pow_pos hR 2),mul_comm (R^2)]
    exact hz i
  obtain ⟨t,ht,hb⟩ := attain_first (rescale R x) _
    (compact_time hn _ _ hh (fun _ _ _ => rfl))
  exact ⟨t,(scale_first hR x t).mp ht,hb⟩

#print axioms fits_orbit
#print axioms compact_time
#print axioms ball_first

end HK.Euclidean.HD
end
