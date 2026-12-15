import Challenge
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Calibration at radius one using translated copies of the equally spaced
profiles in Hegarty and Wedin (arXiv:1406.0819, Theorem 1.1).
Every time is witnessed by exact equality and minimality for this input.
-/

namespace HK.Sanity

private theorem noEarlier {n t : ℕ} {x : Profile n}
    (hne : trajectory 1 x (t+1) ≠ trajectory 1 x t) :
    ∀ s < t+1, ¬ FrozenAt 1 x s := by
  intro s hs hf
  apply hne
  have hst := Nat.le_of_lt_succ hs
  clear hs hne
  induction t, hst using Nat.le_induction with
  | base => exact hf
  | succ t _ ih => exact congrArg (step 1) ih

#print axioms noEarlier

theorem two :
    FrozenAt 1 ![0, 1] 1 ∧ ∀ t < 1, ¬ FrozenAt 1 ![0, 1] t := by
  have agents : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have h1 : trajectory 1 ![0, 1] 1 = ![1/2, 1/2] := by
    rw [trajectory, trajectory]
    funext i
    fin_cases i <;> norm_num [step, neighbors, agents, Finset.filter_insert,
      Finset.filter_singleton, abs_le]
  constructor
  · unfold FrozenAt
    rw [trajectory, h1]
    funext i
    fin_cases i <;> norm_num [step, neighbors, agents, Finset.filter_insert,
      Finset.filter_singleton, abs_le]
  · apply noEarlier (t := 0)
    intro h
    rw [h1, trajectory] at h
    have bad := congrFun h 0
    norm_num at bad

#print axioms two

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

set_option maxHeartbeats 650000 in
theorem three :
    FrozenAt 1 ![0, 1, 2] 2 ∧ ∀ t < 2, ¬ FrozenAt 1 ![0, 1, 2] t := by
  have agents : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  have h1 : trajectory 1 ![0, 1, 2] 1 = ![1/2, 1, 3/2] := by
    rw [trajectory, trajectory]
    funext i
    fin_cases i <;> norm_num [step, neighbors, agents, Finset.filter_insert,
      Finset.filter_singleton, abs_le, Finset.sum_insert, Finset.card_insert_of_not_mem,
      n01, n02, n12]
  have h2 : trajectory 1 ![0, 1, 2] 2 = ![1, 1, 1] := by
    rw [trajectory, h1]
    funext i
    fin_cases i <;> norm_num [step, neighbors, agents, Finset.filter_insert,
      Finset.filter_singleton, abs_le, Finset.sum_insert, Finset.card_insert_of_not_mem,
      n01, n02, n12]
  constructor
  · unfold FrozenAt
    rw [trajectory, h2]
    funext i
    fin_cases i <;> norm_num [step, neighbors, agents, Finset.filter_insert,
      Finset.filter_singleton, abs_le, Finset.sum_insert, Finset.card_insert_of_not_mem,
      n01, n02, n12]
  · apply noEarlier (t := 1)
    intro h
    rw [h2, h1] at h
    have bad := congrFun h 0
    norm_num at bad

#print axioms three

set_option maxHeartbeats 3000000 in
/-- Also Kurz (arXiv:2512.18016v2, Example 1).
Two middle agents first agree at round four. Round five is the first
round at which the entire profile has become stationary. -/
theorem four :
    FrozenAt 1 ![0, 1, 2, 3] 5 ∧ ∀ t < 5, ¬ FrozenAt 1 ![0, 1, 2, 3] t := by
  have agents : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have n01 : (0 : Fin 4) ≠ 1 := by decide
  have n02 : (0 : Fin 4) ≠ 2 := by decide
  have n03 : (0 : Fin 4) ≠ 3 := by decide
  have n12 : (1 : Fin 4) ≠ 2 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n23 : (2 : Fin 4) ≠ 3 := by decide
  have h1 : trajectory 1 ![0, 1, 2, 3] 1 = ![1/2, 1, 2, 5/2] := by
    rw [trajectory, trajectory]
    funext i
    fin_cases i <;> norm_num [step, neighbors, agents, Finset.filter_insert,
      Finset.filter_singleton, abs_le, Finset.sum_insert, Finset.card_insert_of_not_mem,
      n01, n02, n03, n12, n13, n23]
  have h2 : trajectory 1 ![0, 1, 2, 3] 2 = ![3/4, 7/6, 11/6, 9/4] := by
    rw [trajectory, h1]
    funext i
    fin_cases i <;> norm_num [step, neighbors, agents, Finset.filter_insert,
      Finset.filter_singleton, abs_le, Finset.sum_insert, Finset.card_insert_of_not_mem,
      n01, n02, n03, n12, n13, n23]
  have h3 : trajectory 1 ![0, 1, 2, 3] 3 = ![23/24, 5/4, 7/4, 49/24] := by
    rw [trajectory, h2]
    funext i
    fin_cases i <;> norm_num [step, neighbors, agents, Finset.filter_insert,
      Finset.filter_singleton, abs_le, Finset.sum_insert, Finset.card_insert_of_not_mem,
      n01, n02, n03, n12, n13, n23]
  have h4 : trajectory 1 ![0, 1, 2, 3] 4 = ![95/72, 3/2, 3/2, 121/72] := by
    rw [trajectory, h3]
    funext i
    fin_cases i <;> norm_num [step, neighbors, agents, Finset.filter_insert,
      Finset.filter_singleton, abs_le, Finset.sum_insert, Finset.card_insert_of_not_mem,
      n01, n02, n03, n12, n13, n23]
  have h5 : trajectory 1 ![0, 1, 2, 3] 5 = ![3/2, 3/2, 3/2, 3/2] := by
    rw [trajectory, h4]
    funext i
    fin_cases i <;> norm_num [step, neighbors, agents, Finset.filter_insert,
      Finset.filter_singleton, abs_le, Finset.sum_insert, Finset.card_insert_of_not_mem,
      n01, n02, n03, n12, n13, n23]
  constructor
  · unfold FrozenAt
    rw [trajectory, h5]
    funext i
    fin_cases i <;> norm_num [step, neighbors, agents, Finset.filter_insert,
      Finset.filter_singleton, abs_le, Finset.sum_insert, Finset.card_insert_of_not_mem,
      n01, n02, n03, n12, n13, n23]
  · apply noEarlier (t := 4)
    intro h
    rw [h5, h4] at h
    have bad := congrFun h 0
    norm_num at bad

#print axioms four

end HK.Sanity
