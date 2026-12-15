import Challenge
import Window
import Harmonic
import Contact
import PathBound
import Geometry

/-! Local geometric conditions for the pressure comparison on a unit-radius wire. -/
noncomputable section
namespace HK.Wire

variable {n l : ℕ} {w : Fin (n+1) → ℕ} {x : Fin (n+1) → ℝ}

/-- Reciprocal mobility at a site, used as its length in the harmonic coordinate. -/
def unitInertia (w : Fin (n+1) → ℕ) (x : Fin (n+1) → ℝ) (j : Fin (n+1)) : ℝ :=
  (w j:ℝ) * ∑ a ∈ heard 1 x j, (w a:ℝ)

theorem one_le_unitInertia (hw : ∀ j, 0 < w j) (x : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    1 ≤ unitInertia w x j := by
  have hwj : 1 ≤ (w j:ℝ) := by exact_mod_cast (show 1 ≤ w j from hw j)
  have hj : j ∈ heard 1 x j := by simp [heard]
  exact one_le_mul_of_one_le_of_one_le hwj (hwj.trans
    (Finset.single_le_sum (f := fun a => (w a:ℝ)) (fun _ _ => Nat.cast_nonneg _) hj))

theorem mobility_mul_unitInertia (hw : ∀ j, 0 < w j) (x : Fin (n+1) → ℝ)
    (j : Fin (n+1)) : mobility w 1 x j * unitInertia w x j = 1 :=
  inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_unitInertia hw x j)))

namespace Plan

/-- Evaluate the target pressure using the old graph even if a new contact
appears at the final step. The geometry and inertia bounds concern the
initial state, while the pressure floor is needed only before the end. -/
theorem compare_window {k t : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {v : Fin (n+1) → ℝ}
    (hk : 2 ≤ k) (hl : l ≤ 3*(q^100*k)) (hw : ∀ j, 0 < w j) (hx : UnitGeometry x)
    (ht : 3 ≤ t) (ht' : t ≤ q^170*k^2)
    (hold : ∀ s, s < t → stiffness w 1 (evolve w 1 x s) = K ∧
      mobility w 1 (evolve w 1 x s) = v)
    {e : Fin l → Fin n} (he : Function.Injective e)
    (hint : ∀ a, 2 ≤ (e a).val ∧ (e a).val+2 < n)
    (hM : ∀ a (j : Fin (n+1)), (e a).val ≤ j.val+2 → j.val ≤ (e a).val+2 →
      unitInertia w x j ≤ 8*(q:ℝ)^2)
    (hclosed : ∀ a j, j ∉ Set.range e → K (e a) j = 0)
    (hwprod : ∀ a, (q:ℝ) ≤ (w (e a).castSucc:ℝ) * w (e a).succ)
    (hp : ∀ a j, 0 ≤ operator K v (e a) j)
    (i a b g : Fin l)
    (hout : ∀ j, j ∉ Set.range e →
      j.val + q^100*k ≤ (e i).val ∨ (e i).val + q^100*k ≤ j.val)
    (hdiag : K (e i) (e i) = 2*(q:ℝ))
    (hcol : ∀ j : Fin l, j ≠ i → K (e j) (e i) = 0)
    (hii : 1/(8*(q:ℝ)) ≤ operator K v (e i) (e i))
    (hia : 1/(8*(q:ℝ)) ≤ operator K v (e i) (e a))
    (hab : 1/(8*(q:ℝ)) ≤ operator K v (e a) (e b))
    (hbg : 1/(8*(q:ℝ)) ≤ operator K v (e b) (e g))
    (hfloor : ∀ s, s < t → ∀ j, (q:ℝ) - ((q:ℝ)^2/2)/(crowd k:ℝ) ≤
      stress w 1 (evolve w 1 x s) j)
    (hg : (q:ℝ)+1/2 ≤ stress w 1 x (e g)) :
    (q:ℝ) < predicted K w 1 x t (e i) := by
  obtain ⟨hK, hv⟩ := hold 0 (by omega)
  change stiffness w 1 x = K at hK
  change mobility w 1 x = v at hv
  subst K v
  have hband := stiffness_far_zero w hx.near hx.far
  have hlo := one_le_unitInertia hw x
  have hpath := path_bounds (A := (operator (stiffness w 1 x) (mobility w 1 x)).submatrix e e)
    (fun c d => hp c (e d)) i a b g hii hia hab hbg
  refine protected_gap hk hl hw zero_lt_one ht ht' hold he ?_ hp ?_
    (coordinate (unitInertia w x) (e i)) ?_ ?_ ?_
    (restricted_stiffness_quadratic he w hx.near hx.far hwprod)
    i g (coordinate_zero _ _) hdiag hcol hpath.1 hpath.2 ?_ ?_
  · intro c j hj
    exact ⟨hclosed c j hj, (stiffness_symm w 1 x j (e c)).trans (hclosed c j hj)⟩
  · exact fun c => operator_interior_sum hband _ _ (hint c).1 (hint c).2
  · exact fun j hj => coordinate_outside hlo (e i) j _ (hout j hj)
  · exact fun c => coordinate_harmonic hband (fun j _ _ => mobility_mul_unitInertia hw x j)
      (e i) (e c) (hint c).1 (hint c).2
  · intro c j hj
    refine (coordinate_jump hband hlo (e i) (e c) (hM c) j (ne_of_gt hj)).trans_eq ?_
    ring
  · intro s hs j
    rw [predicted_true (hold s hs).1]
    exact hfloor s hs j
  · rw [predicted_true (hold 0 (by omega)).1]
    exact hg

#print axioms one_le_unitInertia
#print axioms mobility_mul_unitInertia
#print axioms compare_window

end Plan
end HK.Wire
end
