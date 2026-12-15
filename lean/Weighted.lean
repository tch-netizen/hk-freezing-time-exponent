import Challenge
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A site carries a positive integer number of ordinary HK labels.
No ordering or prescribed graph is needed for this change of coordinates. -/
noncomputable section
namespace HK.Wire

variable {ι : Type} [Fintype ι]

def heard (R : ℝ) (x : ι → ℝ) (i : ι) : Finset ι :=
  Finset.univ.filter fun j => |x j - x i| ≤ R

def siteMean (w : ι → ℕ) (R : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  (∑ j ∈ heard R x i, (w j : ℝ) * x j) / ∑ j ∈ heard R x i, (w j : ℝ)

def evolve (w : ι → ℕ) (R : ℝ) (x : ι → ℝ) : ℕ → ι → ℝ
  | 0 => x
  | t+1 => siteMean w R (evolve w R x t)

def siteOf (w : ι → ℕ) : Fin (∑ i, w i) ≃ (Σ i, Fin (w i)) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

def expand (w : ι → ℕ) (x : ι → ℝ) : Profile (∑ i, w i) :=
  fun a => x ((siteOf w a).1)

theorem expand_injective {w : ι → ℕ} (hw : ∀ i, 0 < w i) :
    Function.Injective (expand w) := by
  intro x y h
  funext i
  have h' := congrFun h ((siteOf w).symm ⟨i, ⟨0, hw i⟩⟩)
  simpa only [expand, Equiv.apply_symm_apply] using h'

theorem heard_sum (w : ι → ℕ) (R : ℝ) (x : ι → ℝ)
    (a : Fin (∑ i, w i)) (f : ι → ℝ) :
    (∑ b ∈ neighbors R (expand w x) a, f (siteOf w b).1) =
      ∑ j ∈ heard R x (siteOf w a).1, (w j : ℝ) * f j := by
  let z := x (siteOf w a).1
  let F : (Σ i, Fin (w i)) → ℝ := fun p => if |x p.1-z| ≤ R then f p.1 else 0
  rw [neighbors, Finset.sum_filter]
  change (∑ b, F (siteOf w b)) = _
  rw [Equiv.sum_comp (siteOf w) F, Fintype.sum_sigma, heard, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp [F, z, Finset.sum_const, nsmul_eq_mul, mul_ite]

theorem step_expand (w : ι → ℕ) (R : ℝ) (x : ι → ℝ) :
    step R (expand w x) = expand w (siteMean w R x) := by
  funext a
  have hd := heard_sum w R x a (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hd
  exact congrArg₂ (fun s d : ℝ => s/d) (heard_sum w R x a x) hd

theorem trajectory_expand (w : ι → ℕ) (R : ℝ) (x : ι → ℝ) (t : ℕ) :
    trajectory R (expand w x) t = expand w (evolve w R x t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [trajectory, ih, step_expand, evolve]

theorem frozen_expand {w : ι → ℕ} (hw : ∀ i, 0 < w i)
    (R : ℝ) (x : ι → ℝ) (t : ℕ) :
    FrozenAt R (expand w x) t ↔ evolve w R x (t+1) = evolve w R x t := by
  rw [FrozenAt, trajectory_expand, trajectory_expand]
  exact (expand_injective hw).eq_iff

theorem site_drift {w : ι → ℕ} (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 < R)
    (x : ι → ℝ) (i : ι) :
    (∑ j ∈ heard R x i, (w j : ℝ)) * (siteMean w R x i - x i) =
      ∑ j ∈ heard R x i, (w j : ℝ)*(x j - x i) := by
  have hi : i ∈ heard R x i := by simp [heard, hR.le]
  have h : 0 < ∑ j ∈ heard R x i, (w j : ℝ) :=
    Finset.sum_pos (fun j _ => Nat.cast_pos.mpr (hw j)) ⟨i, hi⟩
  simp only [mul_sub, siteMean, mul_div_cancel₀ _ h.ne', Finset.sum_sub_distrib]
  rw [Finset.sum_mul]

#print axioms expand_injective
#print axioms heard_sum
#print axioms step_expand
#print axioms trajectory_expand
#print axioms frozen_expand
#print axioms site_drift

end HK.Wire
end
