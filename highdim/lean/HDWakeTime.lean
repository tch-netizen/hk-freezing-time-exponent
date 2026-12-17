import Challenge
import HDSignal

/-! A second bound in terms of the number of rounds at which an
isolated location acquires a new contact. Many such contacts may occur
at once. All other changes of the graph are free in this estimate. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


theorem signal_time (hn : 1 ≤ (n:ℝ)) (x b : VectorProfile n d)
    (hf : ∀ t, frame (orbit 1 x t) b) (T : ℕ) (i : Fin n) (hi : awake (orbit 1 x T) i) :
    -(6086*(n:ℝ)^4+(n:ℝ)^2/32) + (T:ℝ) * ((n:ℝ)/32) -
      9*(n:ℝ)^3 * wakeRounds x T ≤ signal (orbit 1 x T) b i := by
  induction T generalizing i with
  | zero =>
    simpa [wakeRounds] using signal_low (hf 0) i
  | succ T ih =>
    have h := signal_recur hn (hf T) (hf (T+1)) ih hi
    rw [wakeRounds,Finset.sum_range_succ,Nat.cast_succ,Nat.cast_add]
    unfold wakeRounds at h
    rw [orbit]
    linarith only [h]

theorem wake_time (hn : 0 < n) (x : VectorProfile n d) (T : ℕ)
    (h : ∀ t, t < T → ¬ fixed 1 x t) :
    (T:ℝ) ≤ 195778 * (n:ℝ)^3 + 288 * (n:ℝ)^2 * wakeRounds x T := by
  cases T with
  | zero => rw [Nat.cast_zero]; positivity
  | succ T =>
    obtain ⟨b,hf⟩ := frame_exists x
    have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hp : 0 < (n:ℝ) := zero_lt_one.trans_le hn₁
    have hmove : update 1 (orbit 1 x T) ≠ orbit 1 x T := h T (Nat.lt_succ_self _)
    obtain ⟨i,hi⟩ := some_awake hmove
    have hs := (signal_time hn₁ x b hf T i hi).trans (signal_high _ _ _)
    have hm : wakeRounds x T ≤ wakeRounds x (T+1) := by
      rw [wakeRounds,wakeRounds,Finset.sum_range_succ]
      exact Nat.le_add_right _ _
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ hp
    linarith only [hs,mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hm : (wakeRounds x T:ℝ) ≤ wakeRounds x (T+1)) (pow_nonneg hp.le 3),
      pow_le_pow_right₀ hn₁ (by decide : 2 ≤ 4),
      mul_le_mul_of_nonneg_left hn₁ hp.le]

theorem few_wakes_cubic (hn : 0 < n) (x : VectorProfile n d) (T : ℕ)
    (h : ∀ t, t < T → ¬ fixed 1 x t) (hw : wakeRounds x T ≤ n) :
    (T:ℝ) ≤ 196066 * (n:ℝ)^3 := by
  linarith only [wake_time hn x T h,mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hw : (wakeRounds x T:ℝ) ≤ n) (sq_nonneg (n:ℝ))]

#print axioms signal_time
#print axioms wake_time
#print axioms few_wakes_cubic

end HK.Euclidean.HD
end
