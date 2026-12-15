import Challenge
import Operator
import StagePulse

/-! A comparison window ends at the *tentative* new contact. The graph
assumption is required only for the states strictly before the final time. -/
noncomputable section
namespace HK.Wire

variable {n l : ℕ} {w : Fin (n+1) → ℕ} {R : ℝ}
    {x : Fin (n+1) → ℝ} {K : Matrix (Fin n) (Fin n) ℝ} {v : Fin (n+1) → ℝ}

/-- Use the specified stiffness throughout this interval, even at the last state. -/
def predicted (K : Matrix (Fin n) (Fin n) ℝ) (w : Fin (n+1) → ℕ) (R : ℝ)
    (x : Fin (n+1) → ℝ) (s : ℕ) (i : Fin n) : ℝ :=
  ∑ j, K i j * gaps (evolve w R x s) j

theorem predicted_true {s : ℕ} (he : stiffness w R (evolve w R x s) = K)
    (i : Fin n) : predicted K w R x s i = stress w R (evolve w R x s) i := by
  rw [predicted, ← he, stress, pressure_matrix]

theorem predicted_step (hw : ∀ i, 0 < w i) (hR : 0 < R) {s : ℕ}
    (he : stiffness w R (evolve w R x s) = K)
    (hv : mobility w R (evolve w R x s) = v) (i : Fin n) :
    predicted K w R x (s+1) i = ∑ j, operator K v i j * predicted K w R x s j := by
  simp_rw [predicted_true he]
  rw [predicted, evolve, ← he, ← hv]
  exact tentative_flow hw hR _ _

/-- Lower comparison after removing all rows and columns outside an interval. -/
theorem predicted_local (hw : ∀ i, 0 < w i) (hR : 0 < R) {s : ℕ}
    (he : stiffness w R (evolve w R x s) = K)
    (hv : mobility w R (evolve w R x s) = v) {e : Fin l → Fin n}
    (hinj : Function.Injective e) (b : Fin l)
    (hp : ∀ j, 0 ≤ operator K v (e b) j)
    (hr : (∑ j, operator K v (e b) j) = 1)
    (z : ℝ) (hl : ∀ j, z ≤ predicted K w R x s j) :
    (∑ j, (operator K v).submatrix e e b j * (predicted K w R x s (e j) - z)) ≤
      predicted K w R x (s+1) (e b) - z := by
  let f (j : Fin n) := operator K v (e b) j * (predicted K w R x s j - z)
  have hle : (∑ j ∈ Finset.univ.image e, f j) ≤ ∑ j, f j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => mul_nonneg (hp j) (sub_nonneg.mpr (hl j)))
  rw [Finset.sum_image (fun _ _ _ _ hij => hinj hij)] at hle
  refine hle.trans_eq ?_
  unfold f
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hr, one_mul,
    predicted_step hw hR he hv]

namespace Plan

/-- Pressure at the next link is strictly above threshold. The proof uses
the arbitrary-graph step identity and the restricted matrix estimate. -/
theorem protected_gap {k t : ℕ}
    (hk : 2 ≤ k) (hl : l ≤ 3*(q^100*k)) (hw : ∀ i, 0 < w i) (hR : 0 < R)
    (ht : 3 ≤ t) (ht' : t ≤ q^170*k^2)
    (hold : ∀ s, s < t → stiffness w R (evolve w R x s) = K ∧
      mobility w R (evolve w R x s) = v)
    {e : Fin l → Fin n} (he : Function.Injective e)
    (hclosed : ∀ i j, j ∉ Set.range e → K (e i) j = 0 ∧ K j (e i) = 0)
    (hp : ∀ i j, 0 ≤ operator K v (e i) j)
    (hr : ∀ i, (∑ j, operator K v (e i) j) = 1)
    (z : Fin n → ℝ)
    (hout : ∀ j, j ∉ Set.range e → (↑(q^100*k):ℝ)^2 ≤ z j ^ 2)
    (hz : ∀ i, (∑ j, operator K v (e i) j * z j) = z (e i))
    (hjump : ∀ i j, 0 < operator K v (e i) j → |z (e i) - z j| ≤ 16*(q:ℝ)^2)
    (hquad : ∀ y : Fin l → ℝ, (q:ℝ) * (∑ j, y j ^ 2) ≤
      ∑ j, ∑ m, y j * K (e j) (e m) * y m)
    (i g : Fin l) (hi : z (e i) = 0) (hdiag : K (e i) (e i) = 2*(q:ℝ))
    (hcol : ∀ j : Fin l, j ≠ i → K (e j) (e i) = 0)
    (h₃ : 1/(8*(q:ℝ))^4 ≤ ((operator K v).submatrix e e ^ 3) i g)
    (h₄ : 1/(8*(q:ℝ))^4 ≤ ((operator K v).submatrix e e ^ 4) i g)
    (hfloor : ∀ s, s < t → ∀ j, (q:ℝ) - ((q:ℝ)^2/2)/(crowd k:ℝ) ≤
      predicted K w R x s j)
    (hg : (q:ℝ)+1/2 ≤ predicted K w R x 0 (e g)) :
    (q:ℝ) < predicted K w R x t (e i) := by
  let low : ℝ := (q:ℝ) - ((q:ℝ)^2/2)/(crowd k:ℝ)
  let u (s : ℕ) (j : Fin l) := predicted K w R x s (e j) - low
  let L : ℝ := ↑(q^100*k)
  have hL : 0 < L := Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by decide : 0 < q))
    (by omega))
  let b (a : Fin l) := 1 - z (e a)^2 / L^2
  have he₀ := (hold 0 (by omega)).1
  have hsym : K.transpose = K := by
    rw [← he₀]
    exact Matrix.ext (fun a b => stiffness_symm _ _ _ _ _)
  have hinter := restricted_intertwines he (operator_intertwines hsym v) hclosed
  have hu (j : Fin l) : 0 ≤ u 0 j := sub_nonneg.mpr (hfloor 0 (by omega) _)
  have hg' : 1/2 ≤ u 0 g := by
    unfold u low
    linarith only [hg, show 0 ≤ ((q:ℝ)^2/2)/(crowd k:ℝ) by positivity]
  have hstep : ∀ s, s < t → ∀ j,
      (∑ a, (operator K v).submatrix e e j a * u s a) ≤ u (s+1) j := by
    intro s hs j
    exact predicted_local hw hR (hold s hs).1 (hold s hs).2 he j (hp j) (hr j)
      low (hfloor s hs)
  have hsig := stage_pulse hk hl (A := (operator K v).submatrix e e)
    (K := K.submatrix e e) (fun a j => hp a (e j))
    (fun a => restricted_row he a (hp a) (hr a)) b
    (fun _ => sub_le_self _ (by positivity))
    (fun a => tent_step he hL hout a (hp a) (hr a) (hz a) (hjump a))
    hinter hquad i g (by simp [b, hi]) hdiag hcol h₃ h₄ u hu hg' t ht ht' hstep
  unfold u low at hsig
  linarith only [hsig]

#print axioms predicted_true
#print axioms predicted_step
#print axioms predicted_local
#print axioms protected_gap

end Plan
end HK.Wire
end
