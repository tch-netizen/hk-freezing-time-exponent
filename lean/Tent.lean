import Challenge
import Survival

namespace HK.Wire

variable {n l : ℕ} {P K : Matrix (Fin n) (Fin n) ℝ}
variable {e : Fin l → Fin n} {z : Fin n → ℝ} {L D : ℝ}

/-- A bounded jump in a harmonic coordinate raises its second moment
by at most the square of the jump bound. -/
theorem harmonic_second_moment (i : Fin n) (hp : ∀ j, 0 ≤ P i j)
    (hrow : (∑ j, P i j) = 1) (hz : (∑ j, P i j * z j) = z i)
    (hjump : ∀ j, 0 < P i j → |z i - z j| ≤ D) :
    (∑ j, P i j * z j ^ 2) ≤ z i ^ 2 + D ^ 2 := by
  calc
    _ ≤ ∑ j, (P i j * (D ^ 2 - z i ^ 2) + (P i j * z j) * (2 * z i)) := by
      apply Finset.sum_le_sum
      intro j _
      rcases (hp j).eq_or_lt with heq | hpos
      · simp [← heq]
      have hs := pow_le_pow_left₀ (abs_nonneg _) (hjump j hpos) 2
      rw [sq_abs] at hs
      linarith only [mul_le_mul_of_nonneg_left hs hpos.le]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hrow, hz]
      ring

private theorem outside_image (j : Fin n) :
    j ∉ Finset.univ.image e ↔ j ∉ Set.range e := by
  simp [Set.mem_range]

/-- Dropping nonpositive terms outside the selected labels increases the sum. -/
private theorem restrict_nonpos (he : Function.Injective e) (f : Fin n → ℝ)
    (hout : ∀ j, j ∉ Set.range e → f j ≤ 0) :
    (∑ j, f j) ≤ ∑ j, f (e j) := by
  have hs : Finset.univ.image e ⊆ Finset.univ := Finset.subset_univ _
  have hcut := Finset.sum_sdiff hs (f := f)
  rw [Finset.sum_image (fun _ _ _ _ h => he h)] at hcut
  have hrest : (∑ j ∈ Finset.univ \ Finset.univ.image e, f j) ≤ 0 :=
    Finset.sum_nonpos fun j hj => hout j ((outside_image j).mp (Finset.mem_sdiff.mp hj).2)
  exact hcut.symm.le.trans (add_le_of_nonpos_left hrest)

/-- Restricting a nonnegative row of total mass one gives mass at most one. -/
theorem restricted_row (he : Function.Injective e) (i : Fin l)
    (hp : ∀ j, 0 ≤ P (e i) j) (hrow : (∑ j, P (e i) j) = 1) :
    (∑ j, P.submatrix e e i j) ≤ 1 := by
  have hle := restrict_nonpos he (fun j => -P (e i) j) (fun j _ => neg_nonpos.mpr (hp j))
  simp only [Finset.sum_neg_distrib, hrow, neg_le_neg_iff] at hle
  exact hle

/-- Use the parabola 1 − z²/L² on the restricted coordinates. Every
omitted term is nonpositive because its coordinate lies outside the band. -/
theorem tent_step (he : Function.Injective e) (hL : 0 < L)
    (hout : ∀ j, j ∉ Set.range e → L ^ 2 ≤ z j ^ 2)
    (i : Fin l) (hp : ∀ j, 0 ≤ P (e i) j) (hrow : (∑ j, P (e i) j) = 1)
    (hz : (∑ j, P (e i) j * z j) = z (e i))
    (hjump : ∀ j, 0 < P (e i) j → |z (e i) - z j| ≤ D) :
    1 - z (e i) ^ 2 / L ^ 2 - D ^ 2 / L ^ 2 ≤
      ∑ j, P.submatrix e e i j * (1 - z (e j) ^ 2 / L ^ 2) := by
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hm := harmonic_second_moment (e i) hp hrow hz hjump
  calc
    _ ≤ ∑ j, P (e i) j * (1 - z j ^ 2 / L ^ 2) := by
      simp only [mul_sub, mul_one, ← mul_div_assoc, Finset.sum_sub_distrib, hrow]
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      have hdiv := div_le_div_of_nonneg_right hm hL2.le
      rw [add_div] at hdiv
      simp only [div_eq_mul_inv] at hdiv
      linarith only [hdiv]
    _ ≤ _ := by
      apply restrict_nonpos he (fun j => P (e i) j * (1 - z j ^ 2 / L ^ 2))
      intro j hj
      exact mul_nonpos_of_nonneg_of_nonpos (hp j)
        (sub_nonpos.mpr ((one_le_div hL2).mpr (hout j hj)))

/-- The killed chain retains at least half its row mass for 2sD² ≤ L²
when started at a label of coordinate zero. -/
theorem tent_survival (he : Function.Injective e) (hL : 0 < L)
    (hout : ∀ j, j ∉ Set.range e → L ^ 2 ≤ z j ^ 2)
    (hp : ∀ i j, 0 ≤ P (e i) j) (hrow : ∀ i, (∑ j, P (e i) j) = 1)
    (hz : ∀ i, (∑ j, P (e i) j * z j) = z (e i))
    (hjump : ∀ i j, 0 < P (e i) j → |z (e i) - z j| ≤ D)
    (s : ℕ) (i : Fin l) (hi : z (e i) = 0) (ht : 2 * (s : ℝ) * D ^ 2 ≤ L ^ 2) :
    1 / 2 ≤ ∑ j, ((P.submatrix e e)^s) i j := by
  refine survival (P := P.submatrix e e) (fun a j => hp a (e j))
    (fun a => restricted_row he a (hp a) (hrow a))
    (fun j => 1 - z (e j) ^ 2 / L ^ 2) (fun j => sub_le_self _ (by positivity))
    (show 0 ≤ D ^ 2 / L ^ 2 by positivity)
    (fun a => tent_step he hL hout a (hp a) (hrow a) (hz a) (hjump a)) s i
    (by simp [hi]) ?_
  rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hL), one_mul]
  exact ht

private theorem restrict_support (he : Function.Injective e) (f : Fin n → ℝ)
    (hout : ∀ j, j ∉ Set.range e → f j = 0) :
    (∑ j, f j) = ∑ j, f (e j) := by
  have hs : Finset.univ.image e ⊆ Finset.univ := Finset.subset_univ _
  have heq := Finset.sum_subset hs (f := f) (fun j _ hj => hout j ((outside_image j).mp hj))
  rw [Finset.sum_image (fun _ _ _ _ h => he h)] at heq
  exact heq.symm

/-- If K does not couple the chosen block to its complement in either
direction, the intertwining relation survives restriction to the block.
Transitions of P across the block boundary are allowed. -/
theorem restricted_intertwines (he : Function.Injective e) (h : P * K = K * P.transpose)
    (hclosed : ∀ i j, j ∉ Set.range e → K (e i) j = 0 ∧ K j (e i) = 0) :
    P.submatrix e e * K.submatrix e e =
      K.submatrix e e * (P.submatrix e e).transpose := by
  ext i j
  have hij := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A (e i) (e j)) h
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hij
  rw [restrict_support he (fun a => P (e i) a * K a (e j))
        (by intro a ha; simp only [(hclosed j a ha).2, mul_zero]),
      restrict_support he (fun a => K (e i) a * P (e j) a)
        (by intro a ha; simp only [(hclosed i a ha).1, zero_mul])] at hij
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact hij

#print axioms harmonic_second_moment
#print axioms restricted_row
#print axioms tent_step
#print axioms tent_survival
#print axioms restricted_intertwines

end HK.Wire
