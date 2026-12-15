import Challenge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace HK

/-- If every present interaction has length at most a quarter of the
radius, a single synchronous round takes the profile to a fixed point. -/
theorem short_edges {n : ℕ} {R : ℝ} (hR : 0 < R) (x : Profile n)
    (h : ∀ i j : Fin n, j ∈ neighbors R x i → x j - x i ≤ R / 4) :
    step R (step R x) = step R x := by
  have self (y : Profile n) (i : Fin n) : i ∈ neighbors R y i := by
    simp [neighbors, hR.le]
  have pos (y : Profile n) (i : Fin n) : 0 < ((neighbors R y i).card : ℝ) := by
    rw [Nat.cast_pos, Finset.card_pos]
    exact ⟨i, self y i⟩
  have mem (i j : Fin n) : j ∈ neighbors R x i ↔
      x j - x i ≤ R ∧ x i - x j ≤ R := by
    simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and, abs_sub_le_iff]
  have symm {i j : Fin n} (hij : j ∈ neighbors R x i) : i ∈ neighbors R x j :=
    (mem j i).mpr ((mem i j).mp hij).symm
  have trans {i j a : Fin n} (hij : j ∈ neighbors R x i)
      (hja : a ∈ neighbors R x j) : a ∈ neighbors R x i := by
    rw [mem]
    exact ⟨by linarith only [hR, h i j hij, h j a hja],
      by linarith only [hR, h j i (symm hij), h a j (symm hja)]⟩
  -- Distinct old components remain separated after taking both means.
  have sep (i j : Fin n) (hij : R < x j - x i) : R < step R x j - step R x i := by
    have gap (a : Fin n) (ha : a ∈ neighbors R x i)
        (b : Fin n) (hb : b ∈ neighbors R x j) : R < x b - x a := by
      have hq : R / 4 < x b - x a := by
        linarith only [hR, hij, h i a ha, h b j (symm hb)]
      by_contra! hle
      exact not_le_of_gt hq (h a b ((mem a b).mpr ⟨hle, by linarith only [hR, hq]⟩))
    have lower (b : Fin n) (hb : b ∈ neighbors R x j) : step R x i + R < x b := by
      rw [← lt_sub_iff_add_lt, step, div_lt_iff₀ (pos x i), mul_comm,
        ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_lt_sum_of_nonempty ⟨i, self x i⟩
      intro a ha
      linarith only [gap a ha b hb]
    rw [lt_sub_iff_add_lt, add_comm, show step R x j =
        (∑ b ∈ neighbors R x j, x b) / ((neighbors R x j).card : ℝ) from rfl,
      lt_div_iff₀ (pos x j), mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_lt_sum_of_nonempty ⟨j, self x j⟩ lower
  have same (i j : Fin n) (hij : j ∈ neighbors R (step R x) i) :
      step R x j = step R x i := by
    have hh := abs_sub_le_iff.mp (Finset.mem_filter.mp hij).2
    have old : j ∈ neighbors R x i := (mem i j).mpr
      ⟨le_of_not_gt fun hgt => not_le_of_gt (sep i j hgt) hh.1,
       le_of_not_gt fun hgt => not_le_of_gt (sep j i hgt) hh.2⟩
    have eq : neighbors R x j = neighbors R x i := by
      ext a
      exact ⟨trans old, trans (symm old)⟩
    simp only [step, eq]
  funext i
  change (∑ j ∈ neighbors R (step R x) i, step R x j) /
    ((neighbors R (step R x) i).card : ℝ) = step R x i
  rw [div_eq_iff (pos _ _).ne', mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl (same i)

#print axioms short_edges

end HK
