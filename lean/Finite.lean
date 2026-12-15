import Challenge
import Exponent
import Energy
import ShortEdges
import Flux

namespace HK

variable {n : ℕ} {R : ℝ}

theorem energy_range (R : ℝ) (x : Profile n) :
    0 ≤ energy R x ∧ energy R x ≤ (n : ℝ)^2 * R^2 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      le_min (sq_nonneg _) (sq_nonneg _)
  calc
    energy R x ≤ ∑ _i : Fin n, ∑ _j : Fin n, R^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => min_le_right _ _
    _ = _ := by simp [sq, mul_assoc]

/-- A nonfixed next state forces a definite energy loss in the present round. -/
theorem energy_progress (hR : 0 < R) (x : Profile n)
    (h : step R (step R x) ≠ step R x) :
    R^2 < 16 * (n:ℝ)^4 * (energy R x - energy R (step R x)) := by
  have hl := mt (short_edges hR x) h
  push_neg at hl
  obtain ⟨i, j, he, hij⟩ := hl
  obtain ⟨a, ha⟩ := flux hR x i j he hij
  have hs := pow_lt_pow_left₀ ha hR.le (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow, sq_abs] at hs
  calc
    R^2 < _ := hs
    _ = 16 * (n:ℝ)^4 * (4 * (step R x a - x a)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (energy_drop hR x a) (by positivity)

private theorem elapsed (hR : 0 < R) (x : Profile n) (T : ℕ)
    (h : ∀ t : ℕ, t ≤ T → ¬ FrozenAt R x t) :
    (T : ℝ) * R^2 ≤ 16 * (n:ℝ)^4 * (energy R x - energy R (trajectory R x T)) := by
  induction T with
  | zero => simp [trajectory]
  | succ t ih =>
    have hp := energy_progress hR (trajectory R x t) (h (t+1) le_rfl)
    have ht := ih fun u hu => h u (Nat.le_succ_of_le hu)
    rw [Nat.cast_succ, trajectory]
    linarith only [hp, ht]

/-- A coarse uniform guarantee used to produce actual first times. -/
theorem first_by (hR : 0 < R) (x : Profile n) :
    ∃ T : ℕ, FirstFreeze R x T ∧ T ≤ 16*n^6+1 := by
  classical
  have ex : ∃ t : ℕ, t ≤ 16*n^6+1 ∧ FrozenAt R x t := by
    by_contra! h
    have ht := elapsed hR x (16*n^6+1) h
    push_cast at ht
    have hr := sub_le_self (energy R x) (energy_range R (trajectory R x (16*n^6+1))).1
    have hle := mul_le_mul_of_nonneg_left (hr.trans (energy_range R x).2)
      (show 0 ≤ 16*(n:ℝ)^4 by positivity)
    linarith only [ht, hle, sq_pos_of_pos hR]
  have hs := Nat.find_spec ex
  refine ⟨Nat.find ex, ⟨hs.2, ?_⟩, hs.1⟩
  intro t ht hf
  exact Nat.find_min ex ht ⟨ht.le.trans hs.1, hf⟩

theorem finite_worst_case : FiniteWorstCase := by
  intro n _
  exact ⟨16*n^6+1, fun _ hR x => first_by hR x⟩

#print axioms energy_range
#print axioms energy_progress
#print axioms first_by
#print axioms finite_worst_case

end HK
