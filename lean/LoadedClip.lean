import Challenge
import Cumulative
import Half
import Geometry

/-! A reflecting pressure operator with a nonnegative load subtracted
at the left endpoint. The output is computed with the old stiffness. -/

namespace HK.Wire

variable {n N : ℕ}

theorem loaded_clipped (P : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (q : ℝ)
    (F G : Fin (N+1) → ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i, ∑ j, P i j = 1)
    (hc : ∀ i j : Fin (N+1), j.val = i.val+1 → CumulativeOrder (P i) (P j))
    (hclip : Monotone fun i => min (F i - q) 0)
    (h₀ : G 0 ≤ ∑ j, P 0 j * F j)
    (hrest : ∀ i, i ≠ 0 → G i = ∑ j, P i j * F j) :
    Monotone fun i => min (G i - q) 0 := by
  have shift (i : Fin (N+1)) :
      (∑ j, P i j * (F j-q)) = (∑ j, P i j * F j) - q := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  have step (a b : Fin (N+1)) (hab : b.val = a.val+1) :
      min (G a-q) 0 ≤ min (G b-q) 0 := by
    have hrow := (hc a b hab).clipped (hp a) (hp b) (hs a) (hs b)
      (fun i => F i-q) hclip
    have hb : b ≠ 0 := by
      intro h
      rw [h, Fin.val_zero] at hab
      omega
    rw [shift a, shift b, ← hrest b hb] at hrow
    refine le_trans ?_ hrow
    apply min_le_min _ le_rfl
    apply sub_le_sub_right
    by_cases ha : a = 0
    · rwa [ha]
    · exact (hrest a ha).le
  intro i j
  induction j using Fin.induction with
  | zero =>
    intro h
    rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero h)]
  | succ j ih =>
    intro h
    rcases h.eq_or_lt with he | he
    · rw [he]
    · exact (ih (Nat.le_of_lt_succ he)).trans (step j.castSucc j.succ rfl)

#print axioms loaded_clipped

/-- The pressure of an actual ordered profile is nonnegative on all cuts. -/
theorem stress_nonneg (w : Fin (n+1) → ℕ) {x : Fin (n+1) → ℝ} (hx : UnitGeometry x)
    (a : Fin n) : 0 ≤ stress w 1 x a := by
  rw [stress, pressure_matrix]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (stiffness_nonneg w 1 x a j) (hx.adjacent j).1.le

#print axioms stress_nonneg

theorem tentative_clipped {w : Fin (n+1) → ℕ} {x : Fin (n+1) → ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} {v : Fin (n+1) → ℝ}
    (h : N+1 ≤ n) (q : ℝ) (hw : ∀ i, 0 < w i) (hx : UnitGeometry x)
    (he : stiffness w 1 x = K) (hv : mobility w 1 x = v)
    (hclosed : ∀ i j, j ∉ Set.range (halfGap h) → K (halfGap h i) j = 0)
    (hload : ∀ i, i ≠ 0 → K (halfGap h i) (halfGap h 0) = 0)
    (hcentre : siteMean w 1 x (halfEnd h) - x (halfEnd h) = 0)
    (hp : ∀ i j, 0 ≤ halfOperator h K v i j)
    (hc : ∀ i j : Fin (N+1), j.val = i.val+1 →
      CumulativeOrder (halfOperator h K v i) (halfOperator h K v j))
    (hclip : Monotone fun i => min (stress w 1 x (halfGap h i) - q) 0) :
    Monotone fun i =>
      min ((∑ j, K (halfGap h i) j * gaps (siteMean w 1 x) j) - q) 0 := by
  have hzero : v (halfEnd h) * divergence (stress w 1 x) (halfEnd h) = 0 := by
    rw [← hv]
    exact (velocity_incidence hw zero_lt_one x (halfEnd h)).symm.trans hcentre
  have flow (i : Fin (N+1)) :
      (∑ j, K (halfGap h i) j * gaps (siteMean w 1 x) j) =
        (∑ j, halfOperator h K v i j * stress w 1 x (halfGap h j)) -
          K (halfGap h i) (halfGap h 0) * (v 0 * stress w 1 x (halfGap h 0)) := by
    have ht := tentative_flow hw zero_lt_one x (halfGap h i)
    rw [he, hv] at ht
    exact ht.trans (half_operator_eq h _ hclosed hzero i)
  refine loaded_clipped (halfOperator h K v) q (fun i => stress w 1 x (halfGap h i))
    (fun i => ∑ j, K (halfGap h i) j * gaps (siteMean w 1 x) j)
    hp (half_row_sum h K v) hc hclip ?_ ?_
  · dsimp only
    rw [flow]
    apply sub_le_self
    rw [← he, ← hv]
    exact mul_nonneg (stiffness_nonneg _ _ _ _ _) (mul_nonneg
      (by unfold mobility; positivity) (stress_nonneg w hx _))
  · intro i hi
    dsimp only
    rw [flow, hload i hi, zero_mul, sub_zero]

#print axioms tentative_clipped

end HK.Wire
