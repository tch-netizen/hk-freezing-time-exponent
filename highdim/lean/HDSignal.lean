import Challenge
import HDActivity
import HDConcave
import HDSites

/-! Propagate a common lower bound on tests at active positions.
A newly active label needs one edge of slack, independent of how
many labels wake in the same round. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


def signal (x b : VectorProfile n d) (i : Fin n) : ℝ :=
  testValue x b (point x b i) - 6086 * (n:ℝ)^2 * energy x - (n:ℝ) / 32 * sites x

variable {x b : VectorProfile n d} {i : Fin n}

theorem signal_low (hf : frame x b) (i : Fin n) :
    -(6086 * (n:ℝ)^4 + (n:ℝ)^2/32) ≤ signal x b i := by
  have ht : 0 ≤ testValue x b (point x b i) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (overlap_nn x j)
      (kernel_nn (Nat.cast_nonneg _) (hf.1 j) (hf.1 i))
  have hs : (sites x:ℝ) ≤ n := Nat.cast_le.mpr (sites_le x)
  unfold signal
  linarith only [ht,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left (energy_le x) (sq_nonneg (n:ℝ))]

theorem signal_high (x b : VectorProfile n d) (i : Fin n) :
    signal x b i ≤ 32 * (n:ℝ)^4 := by
  have ht : testValue x b (point x b i) ≤ 32 * (n:ℝ)^4 := by
    calc
      _ ≤ ∑ k, overlap x k * (32*(n:ℝ)^2) := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (kernel_le (Nat.cast_nonneg _) _ _) (overlap_nn x k)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        linarith only [mul_le_mul_of_nonneg_right (overlap_total x) (sq_nonneg (n:ℝ))]
  exact (sub_le_self _ (by positivity)).trans
    ((sub_le_self _ (mul_nonneg (by positivity) (energy_nn x))).trans ht)

theorem signal_enter (hn : 1 ≤ (n:ℝ)) (hf : frame x b) (hg : frame (update 1 x) b)
    (hi : awake x i) :
    signal x b i + (n:ℝ)/32 ≤ testValue (update 1 x) b (point x b i) -
      6086 * (n:ℝ)^2 * energy (update 1 x) - (n:ℝ)/32 * sites (update 1 x) := by
  have h := test_step hn hf hg (hf.1 i)
  unfold loss at h
  unfold signal
  obtain ⟨hle,himp⟩ := count_step x
  rcases hle.eq_or_lt with he|hlt
  · rw [he]
    linarith only [h,awake_action hn hf (himp he) hi]
  have hc : (sites (update 1 x):ℝ) + 1 ≤ sites x := by exact_mod_cast Nat.succ_le_of_lt hlt
  linarith only [h,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) n),
    (strain_nn x).trans (strain_action hn hf (point x b i))]

theorem signal_next (hn : 1 ≤ (n:ℝ)) (hf : frame x b) (hg : frame (update 1 x) b)
    {a : ℝ} (ha : ∀ j, awake x j → a ≤ signal x b j) (hi : awake x i) :
    a + (n:ℝ)/32 ≤ signal (update 1 x) b i := by
  obtain ⟨j,hj,hmean⟩ := test_neighbor hf (update 1 x) i
  have h := awake_neighbor hi hj
  apply (add_le_add_right (ha j h) _).trans
  apply (signal_enter hn hf hg h).trans
  unfold signal
  linarith only [hmean]

theorem signal_recur (hn : 1 ≤ (n:ℝ)) (hf : frame x b) (hg : frame (update 1 x) b)
    {a : ℝ} (ha : ∀ j, awake x j → a ≤ signal x b j) (hi : awake (update 1 x) i) :
    a + (n:ℝ)/32 - 9*(n:ℝ)^3 * wakeCost x ≤ signal (update 1 x) b i := by
  by_cases hold : awake x i
  · exact (sub_le_self _ (by positivity)).trans (signal_next hn hf hg ha hold)
  obtain ⟨j,hj,h⟩ := awakening_neighbor hi hold
  rw [wakeCost_one hi hold,Nat.cast_one]
  have hs := signal_next hn hf hg ha h
  unfold signal at hs ⊢
  linarith only [hs,test_edge hg hj]

#print axioms signal_low
#print axioms signal_high
#print axioms signal_next
#print axioms signal_recur

end HK.Euclidean.HD
end
