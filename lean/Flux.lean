import Challenge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace HK

private theorem row_mass {n : ℕ} {R : ℝ} (hR : 0 < R)
    (x : Profile n) (a : Fin n) :
    (∑ b ∈ neighbors R x a, (x b - x a)) =
      ((neighbors R x a).card : ℝ) * (step R x a - x a) := by
  have hmem : a ∈ neighbors R x a := by simp [neighbors, hR.le]
  have hcard : 0 < (neighbors R x a).card := Finset.card_pos.mpr ⟨a, hmem⟩
  have hne : ((neighbors R x a).card : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_sub, step, mul_div_cancel₀ _ hne]

/-- A cut counts each crossing in both directions. For an arbitrary weight,
symmetry converts the pair sum to the degree-weighted one-step change. -/
private theorem weighted_flux {n : ℕ} {R : ℝ} (hR : 0 < R)
    (x : Profile n) (w : Fin n → ℝ) :
    (∑ a : Fin n, ∑ b ∈ neighbors R x a, (w a - w b) * (x b - x a)) =
       2 * ∑ a : Fin n, w a * (((neighbors R x a).card : ℝ) *
         (step R x a - x a)) := by
  let f := fun a b : Fin n =>
    if |x b - x a| ≤ R then w a * (x b - x a) else 0
  have hpair : ∀ a : Fin n,
      (∑ b ∈ neighbors R x a, (w a - w b) * (x b - x a)) =
      ∑ b : Fin n, (f a b + f b a) := by
    intro a
    rw [neighbors, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    simp only [f, abs_sub_comm (x a) (x b)]
    split <;> ring
  have hrow : ∀ a : Fin n,
      (∑ b : Fin n, f a b) =
      w a * (((neighbors R x a).card : ℝ) * (step R x a - x a)) := by
    intro a
    rw [← row_mass hR x a, Finset.mul_sum, neighbors, Finset.sum_filter]
  have hsym : (∑ a : Fin n, ∑ b : Fin n, f b a) =
      ∑ a : Fin n, ∑ b : Fin n, f a b := Finset.sum_comm
  simp only [hpair, Finset.sum_add_distrib]
  rw [hsym, ← two_mul]
  simp only [hrow]

/-- An edge longer than R/4 supplies a positive cut flux, forcing a displacement
somewhere among the original labelled agents. -/
theorem flux {n : ℕ} {R : ℝ} (hR : 0 < R) (x : Profile n) (i j : Fin n)
    (he : j ∈ neighbors R x i) (hl : R/4 < x j - x i) :
    ∃ a : Fin n, R < 8 * (n:ℝ)^2 * |step R x a - x a| := by
  let w : Fin n → ℝ := fun a => if x a ≤ x i then 1 else 0
  have hpos : ∀ a b : Fin n, 0 ≤ (w a - w b) * (x b - x a) := by
    intro a b
    dsimp [w]
    split <;> split <;> linarith
  have hrow : ∀ a : Fin n,
      0 ≤ ∑ b ∈ neighbors R x a, (w a - w b) * (x b - x a) :=
    fun a => Finset.sum_nonneg (fun b _ => hpos a b)
  have hji : ¬ x j ≤ x i := by linarith
  have hlo : x j - x i ≤
      ∑ a : Fin n, ∑ b ∈ neighbors R x a, (w a - w b) * (x b - x a) := by
    calc
      x j - x i = (w i - w j) * (x j - x i) := by simp [w, hji]
      _ ≤ ∑ b ∈ neighbors R x i, (w i - w b) * (x b - x i) :=
        Finset.single_le_sum (f := fun b => (w i - w b) * (x b - x i))
          (fun b _ => hpos i b) he
      _ ≤ _ := Finset.single_le_sum
        (f := fun a => ∑ b ∈ neighbors R x a, (w a - w b) * (x b - x a))
        (fun a _ => hrow a) (Finset.mem_univ i)
  rw [weighted_flux hR x w] at hlo
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
    (fun b : Fin n => |step R x b - x b|) ⟨i, Finset.mem_univ i⟩
  refine ⟨a, ?_⟩
  have hbound : ∀ b : Fin n, w b * (((neighbors R x b).card : ℝ) *
      (step R x b - x b)) ≤ (n:ℝ) * |step R x a - x a| := by
    intro b
    have hc : (neighbors R x b).card ≤ n := by
      simpa using Finset.card_le_univ (neighbors R x b)
    have hm : step R x b - x b ≤ |step R x a - x a| :=
      (le_abs_self _).trans (ha b (Finset.mem_univ b))
    dsimp [w]
    split
    · rw [one_mul]
      exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (abs_nonneg _))
    · rw [zero_mul]
      positivity
  have hhi : (∑ b : Fin n, w b * (((neighbors R x b).card : ℝ) *
      (step R x b - x b))) ≤ (n:ℝ)^2 * |step R x a - x a| := by
    refine (Finset.sum_le_sum (fun b _ => hbound b)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  linarith only [hl, hlo, hhi]

#print axioms flux

end HK
