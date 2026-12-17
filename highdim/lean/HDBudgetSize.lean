import Challenge
import HDFlexible

/-! A quantitative bound depending only on the volumes at the two ends.
The free scalar q can be chosen after seeing those volumes. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}

variable {q : ℝ}

theorem earned_interval (hn : 1 ≤ (n:ℝ)) (hq : (n:ℝ) ≤ q) (x b : VectorProfile n d)
    (hf : ∀ t, frame (orbit 1 x t) b) (T : ℕ) (h : ∀ t, t < T → ¬ fixed 1 x t) :
    (T:ℝ) * ((n:ℝ)*q/128) ≤ earned q (orbit 1 x T) b - earned q x b := by
  induction T with
  | zero => simp [orbit]
  | succ T ih =>
    have hs : (n:ℝ)*q/128 ≤ earned q (orbit 1 x (T+1)) b - earned q (orbit 1 x T) b :=
      earned_step hn hq (hf T) (hf (T+1)) (h T (Nat.lt_succ_self _))
    have ht := ih fun t ht => h t (Nat.lt_succ_of_lt ht)
    rw [Nat.cast_succ]
    linarith only [hs,ht]

theorem budget_size (hn : 1 ≤ (n:ℝ)) (hq : (n:ℝ) ≤ q) (x : VectorProfile n d)
    (T : ℕ) (h : ∀ t, t < T → ¬ fixed 1 x t) :
    ((T:ℝ)-n) * q ≤ 783104 * (n:ℝ) * volume (orbit 1 x T)^2 +
      4352 * q^2 * (volume (orbit 1 x T) - volume x) := by
  obtain ⟨b,hf⟩ := frame_exists x
  have ht := earned_interval hn hq x b hf T h
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have hq₀ := hp.le.trans hq
  have h₀ : 0 ≤ paired x x b := paired_nn (hf 0)
  have h₁ := pair_volume (orbit 1 x T) b
  have h₂ := mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg (volume x))
  have h₃ := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (sites_le x) : (sites x:ℝ) ≤ n) (mul_nonneg hp.le hq₀)
  have h₄ := mul_nonneg (mul_nonneg hp.le hq₀)
    (Nat.cast_nonneg (α := ℝ) (sites (orbit 1 x T)))
  unfold earned at ht
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht,h₀,h₁,h₂,h₃,h₄]

theorem volume_lower (x : VectorProfile n d) : (n:ℝ) ≤ volume x := by
  calc
    _ = ∑ _i : Fin n, (1:ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => (mass_one x i).trans (mass_overlap x i)

theorem adaptive_bound (hn : 1 ≤ (n:ℝ)) (x : VectorProfile n d)
    (T : ℕ) (h : ∀ t, t < T → ¬ fixed 1 x t) :
    (T:ℝ) ≤ n + 787456 * Real.sqrt ((n:ℝ) * volume (orbit 1 x T)) *
      volume (orbit 1 x T) := by
  let M := volume (orbit 1 x T)
  let q := Real.sqrt ((n:ℝ) * M)
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have hM : (n:ℝ) ≤ M := volume_lower _
  have hq : (n:ℝ) ≤ q := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (mul_nonneg hp.le (hp.le.trans hM)),sq]
    exact mul_le_mul_of_nonneg_left hM hp.le
  have hs : q^2 = (n:ℝ) * M := Real.sq_sqrt (mul_nonneg hp.le (hp.le.trans hM))
  have hb := budget_size hn hq x T h
  change ((T:ℝ)-n) * q ≤ 783104 * (n:ℝ) * M^2 + 4352*q^2*(M - volume x) at hb
  change (T:ℝ) ≤ n + 787456*q*M
  apply le_of_mul_le_mul_right _ (hp.trans_le hq)
  linarith only [hb, congrArg (fun a : ℝ => a * M) hs,
    mul_nonneg (sq_nonneg q) (volume_nn x)]

#print axioms budget_size
#print axioms adaptive_bound

end HK.Euclidean.HD
end
