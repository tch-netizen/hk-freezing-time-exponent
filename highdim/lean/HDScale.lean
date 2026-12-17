import Challenge
import HDBase

/-! A positive change of length unit preserves the whole labelled orbit,
including the first fixed time. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


def rescale (R : ℝ) (x : VectorProfile n d) : VectorProfile n d := fun i => R⁻¹ • x i

variable {R : ℝ}

theorem scale_rows (hR : 0 < R) (x : VectorProfile n d) (i : Fin n) :
    listeners 1 (rescale R x) i = listeners R x i := by
  ext j
  simp only [listeners, rescale, Finset.mem_filter, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR, mul_one]

theorem scale_update (hR : 0 < R) (x : VectorProfile n d) :
    update 1 (rescale R x) = rescale R (update R x) := by
  funext i
  rw [update, scale_rows hR]
  unfold rescale update
  rw [← Finset.smul_sum, smul_comm]

theorem scale_orbit (hR : 0 < R) (x : VectorProfile n d) (t : ℕ) :
    orbit 1 (rescale R x) t = rescale R (orbit R x t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit, ih, scale_update hR, orbit]

theorem scale_first (hR : 0 < R) (x : VectorProfile n d) (t : ℕ) :
    first 1 (rescale R x) t ↔ first R x t := by
  have hinj : Function.Injective (rescale (n := n) (d := d) R) := by
    intro u v h
    funext i
    exact smul_right_injective (EuclideanSpace ℝ (Fin d)) (inv_pos.mpr hR).ne'
      (congrFun h i)
  simp only [first, fixed, scale_orbit hR, hinj.eq_iff]

theorem attain_first (x : VectorProfile n d) (B : ℝ)
    (h : ∀ T : ℕ, (∀ t, t < T → ¬ fixed 1 x t) → (T : ℝ) ≤ B) :
    ∃ T : ℕ, first 1 x T ∧ (T : ℝ) ≤ B := by
  classical
  have hex : ∃ t : ℕ, fixed 1 x t := by
    by_contra he
    obtain ⟨T,hT⟩ := exists_nat_gt B
    exact (not_le_of_gt hT) (h T fun t _ hfix => he ⟨t,hfix⟩)
  have hmin : ∀ t, t < Nat.find hex → ¬ fixed 1 x t := fun _ ht => Nat.find_min hex ht
  exact ⟨_, ⟨Nat.find_spec hex, hmin⟩, h _ hmin⟩

#print axioms scale_first
#print axioms attain_first

end HK.Euclidean.HD
end
