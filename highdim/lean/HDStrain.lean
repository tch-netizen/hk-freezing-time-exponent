import Challenge
import HDQuadraticStep
import HDSize
import HDActivity

/-! Budget the accumulated sum of squared contact lengths.
All powers of distance in this file use units of the confidence radius. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}

variable {x b : VectorProfile n d} {B : ℝ}

theorem strain_positive (hm : noMerge x) (hx : update 1 x ≠ x) :
    1/4 ≤ strain x := by
  obtain ⟨i,j,hj,hne⟩ := some_awake hx
  have hex : ∃ k, exposed x k := by
    by_contra he
    exact hne (equal_of_short hm hj (fun h => he ⟨_,h⟩) (fun h => he ⟨_,h⟩)).symm
  obtain ⟨k,l,hl,hd⟩ := hex
  have ht : ‖x k - x l‖^2 ≤ ∑ j ∈ listeners 1 x k, ‖x k - x j‖^2 :=
    Finset.single_le_sum (f := fun j => ‖x k - x j‖^2) (fun _ _ => sq_nonneg _) hl
  apply le_trans _ (Finset.single_le_sum
    (f := fun i =>  ∑ j ∈ listeners 1 x i, ‖x i - x j‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k))
  apply le_trans _ ht
  nlinarith only [hd]

theorem strain_sites (hx : update 1 x ≠ x) :
    1 ≤ 4 * strain x + ((sites x:ℝ) - sites (update 1 x)) := by
  obtain ⟨hle,himp⟩ := count_step x
  rcases hle.eq_or_lt with he|hlt
  · rw [he]
    linarith only [strain_positive (himp he) hx]
  have hc : (sites (update 1 x):ℝ) + 1 ≤ sites x := by exact_mod_cast Nat.succ_le_of_lt hlt
  linarith only [hc,strain_nn x]

def accumulated (x : VectorProfile n d) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, strain (orbit 1 x t)

theorem duration_strain (x : VectorProfile n d) (T : ℕ) (h : ∀ t, t < T → ¬ fixed 1 x t) :
    (T:ℝ) ≤ 4 * accumulated x T + ((sites x:ℝ) - sites (orbit 1 x T)) := by
  induction T with
  | zero => simp [accumulated,orbit]
  | succ T ih =>
    have hs := strain_sites (x := orbit 1 x T) (h T (Nat.lt_succ_self _))
    have ht := ih fun t ht => h t (Nat.lt_succ_of_lt ht)
    unfold accumulated at ht ⊢
    rw [Finset.sum_range_succ,Nat.cast_succ,orbit]
    linarith only [hs,ht]

theorem ballCredit_nn (hf : fits x b B) : 0 ≤ ballCredit x b B :=
  Finset.sum_nonneg fun i _ => mul_nonneg (overlap_nn x i) (sub_nonneg.mpr (hf.1 i))

theorem ballCredit_le (x b : VectorProfile n d) (B : ℝ) : ballCredit x b B ≤ B * volume x := by
  rw [mul_comm,volume,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (overlap_nn x i)

theorem strain_acc (hB : 0 ≤ B) (hf : ∀ t, fits (orbit 1 x t) b B) (T : ℕ) :
    accumulated x T / 2 ≤ ballCredit (orbit 1 x T) b B - ballCredit x b B +
      (74*B+4*n) * (volume (orbit 1 x T) - volume x) := by
  induction T with
  | zero => simp [accumulated,orbit]
  | succ T ih =>
    have hs := ballCredit_step (hf T) (hf (T+1)) hB
    unfold accumulated at ih ⊢
    rw [Finset.sum_range_succ,orbit,volume_step]
    linarith only [hs,ih]

theorem strain_budget (hB : 0 ≤ B) (hf : ∀ t, fits (orbit 1 x t) b B) (T : ℕ) :
    accumulated x T ≤ (150*B+8*n) * volume (orbit 1 x T) := by
  have hc : 0 ≤ ballCredit x b B := ballCredit_nn (hf 0)
  linarith only [strain_acc hB hf T,hc,ballCredit_le (orbit 1 x T) b B,
    mul_nonneg (show 0 ≤ 74*B + 4*(n:ℝ) by positivity) (volume_nn x)]

theorem radius_budget (hB : 0 ≤ B) (hf : ∀ t, fits (orbit 1 x t) b B) (T : ℕ)
    (h : ∀ t, t < T → ¬ fixed 1 x t) :
    (T:ℝ) ≤ n + (600*B+32*n) * volume (orbit 1 x T) := by
  linarith only [duration_strain x T h,strain_budget hB hf T,
    (Nat.cast_le.mpr (sites_le x) : (sites x:ℝ) ≤ n),
    Nat.cast_nonneg (α := ℝ) (sites (orbit 1 x T))]

#print axioms strain_positive
#print axioms duration_strain
#print axioms strain_acc
#print axioms strain_budget
#print axioms radius_budget

end HK.Euclidean.HD
end
