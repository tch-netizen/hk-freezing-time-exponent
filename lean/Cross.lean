import Challenge
import Front
import Spread
import Drift
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace HK

variable {n : ℕ} {R : ℝ} {x : Profile n} {a : Fin n}

/-- Edges from the front's neighbourhood to its complement, counted once each. -/
noncomputable def crossings (R : ℝ) (x : Profile n) (a : Fin n) : ℕ :=
  ∑ j ∈ neighbors R x a, (neighbors R x j \ neighbors R x a).card

private theorem cross_center (hR : 0 < R) (x : Profile n) (a : Fin n) (z : ℝ) :
    (∑ i ∈ neighbors R x a, (x i - z)) =
      ((neighbors R x a).card : ℝ) * (step R x a - z) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, step,
    mul_div_cancel₀ _ (degree_pos hR x a).ne']

/-- Each edge leaving the old neighbourhood contributes at least half the
radius to its inside endpoint's sum, centered at the new front opinion. -/
private theorem cross_row (hR : 0 < R) (ha : Front R x a)
    (hs : step R x a - x a < R/2) (j : Fin n) (hj : j ∈ neighbors R x a) :
    ((neighbors R x j \ neighbors R x a).card : ℝ) * (R/2) ≤
      (n:ℝ) * (step R x j - step R x a) := by
  have hx := front_le ha j hj
  have hsub : neighbors R x a ⊆ neighbors R x j := by
    intro i hi
    rw [mem_iff]
    constructor <;> linarith only [hx, front_le ha i hi, ((mem_iff x a j).mp hj).1,
      ((mem_iff x a i).mp hi).1]
  have hzero := cross_center hR x a (step R x a)
  rw [sub_self, mul_zero] at hzero
  have he := Finset.sum_sdiff hsub (f := fun b => x b - step R x a)
  rw [hzero, add_zero, cross_center hR] at he
  have hc : (neighbors R x j).card ≤ n := by
    simpa using Finset.card_le_univ (neighbors R x j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (sub_nonneg.mpr (front_mono hR ha j hx)))
  rw [← he, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hji, hai⟩ := Finset.mem_sdiff.mp hi
  have hfar : x a + R < x i := by
    by_contra! h
    apply hai
    rw [mem_iff]
    constructor <;> linarith only [h, hx, ((mem_iff x j i).mp hji).2]
  linarith only [hfar, hs]

private theorem cross_nonneg (hR : 0 < R) (ha : Front R x a)
    (i : Fin n) (hi : i ∈ neighbors R (step R x) a) :
    0 ≤ step R x i - step R x a := by
  apply sub_nonneg.mpr
  apply front_mono hR ha
  by_contra! h
  have hfix := inactive_step hR (show ¬ Active R x i from fun hi' => h.not_le (ha.2 i hi'))
  apply h.not_le
  apply front_le ha
  rw [mem_iff]
  constructor <;> linarith only [h, hR, hfix, front_increases hR ha,
    ((mem_iff (step R x) a i).mp hi).2]

/-- During a slow step, the number of edges leaving the old neighbourhood
forces a proportional displacement of the same label at the next step. -/
theorem cross_bound (hR : 0 < R) (ha : Front R x a)
    (hs : (n:ℝ)*(step R x a - x a) < R/2) :
    (crossings R x a : ℝ) * R ≤ 2*(n:ℝ)^2*(step R (step R x) a - step R x a) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := a.isLt; omega)
  have hsmall : step R x a - x a < R/2 := by
    linarith only [hs, mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr (front_increases hR ha))]
  have htot : (crossings R x a:ℝ)*(R/2) ≤
      (n:ℝ) * (∑ i ∈ neighbors R x a, (step R x i - step R x a)) := by
    rw [crossings, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => cross_row hR ha hsmall j hj
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => step R x i - step R x a)
    (carry hR ha (by linarith only [hs, hR])) (fun i hi _ => cross_nonneg hR ha i hi)
  have hnonneg := Finset.sum_nonneg (f := fun i => step R x i - step R x a)
    (cross_nonneg hR ha)
  rw [cross_center hR] at hsum hnonneg
  have hv := nonneg_of_mul_nonneg_right hnonneg (degree_pos hR (step R x) a)
  have hc : (neighbors R (step R x) a).card ≤ n := by
    simpa using Finset.card_le_univ (neighbors R (step R x) a)
  have hfinal := hsum.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hv)
  linarith only [htot, mul_le_mul_of_nonneg_left hfinal (Nat.cast_nonneg n)]

#print axioms cross_bound

end HK
