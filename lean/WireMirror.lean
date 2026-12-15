import Challenge
import Stage
import PlanReflection

/-! Reflection applies also to tentative pressures, even when the graph
used to evaluate them is older than the position vector. -/

namespace HK.Wire.Plan

variable {k N : ℕ}

private theorem sum_rev {n : ℕ} (f : Fin n → ℝ) :
    (∑ i, f i) = ∑ i : Fin n, f i.rev := by
  symm
  refine Finset.sum_bij (fun i _ => i.rev) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.rev_injective h)
    (fun i _ => ⟨i.rev, Finset.mem_univ _, Fin.rev_rev _⟩) (fun _ _ => rfl)

private theorem spans_rev {n : ℕ} (i j : Fin (n+1)) (a : Fin n) :
    spans j.rev i.rev a.rev = spans i j a := by
  simp only [spans, Fin.val_rev]
  split_ifs <;> first | rfl | omega

theorem state_gap_rev (hk : 0 < k) (u : ℕ) (a : Fin (2*middle k)) :
    gaps (state k u) a.rev = gaps (state k u) a := by
  have hl : a.rev.succ = a.castSucc.rev := by
    apply Fin.ext
    rw [Fin.val_succ, Fin.val_rev, Fin.val_rev]
    change 2*middle k - (a.val+1) + 1 = 2*middle k + 1 - (a.val+1)
    omega
  have hr : a.rev.castSucc = a.succ.rev := by
    apply Fin.ext
    change a.rev.val = a.succ.rev.val
    rw [Fin.val_rev, Fin.val_rev, Fin.val_succ]
    omega
  rw [gaps, gaps, hl, hr]
  unfold state
  linarith only [evolve_rev hk zero_lt_one u a.castSucc, evolve_rev hk zero_lt_one u a.succ]

theorem state_link_rev (hk : 0 < k) (u : ℕ) (i j : Fin (size k)) :
    link (weights k) 1 (state k u) j.rev i.rev = link (weights k) 1 (state k u) i j := by
  have he : state k u i.rev - state k u j.rev = state k u j - state k u i := by
    unfold state
    linarith only [evolve_rev hk zero_lt_one u i, evolve_rev hk zero_lt_one u j]
  rw [link, link, he, weights_rev, weights_rev, mul_comm]

theorem stiffness_rev (hk : 0 < k) (u : ℕ) (a b : Fin (2*middle k)) :
    stiffness (weights k) 1 (state k u) a.rev b.rev =
      stiffness (weights k) 1 (state k u) a b := by
  simp only [stiffness, Matrix.of_apply]
  rw [Finset.sum_comm, sum_rev]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_rev]
  apply Finset.sum_congr rfl
  intro j _
  erw [state_link_rev hk, spans_rev, spans_rev]

theorem oldPressure_rev (hk : 0 < k) (u s : ℕ) (a : Fin (2*middle k)) :
    oldPressure k u s a.rev = oldPressure k u s a := by
  simp only [oldPressure, predicted]
  erw [restart_state]
  rw [sum_rev]
  apply Finset.sum_congr rfl
  intro j _
  rw [stiffness_rev hk, state_gap_rev hk]

theorem stress_rev (hk : 0 < k) (u : ℕ) (a : Fin (2*middle k)) :
    stress (weights k) 1 (state k u) a.rev = stress (weights k) 1 (state k u) a := by
  rw [← pressure_zero, ← pressure_zero, oldPressure_rev hk]

theorem left_extend (hk : 0 < k) (hN : N+1 = middle k) (u s : ℕ) {z : ℝ}
    (h : ∀ a : Fin (N+1), z ≤ leftPressure hN u s a) (i : Fin (2*middle k)) :
    z ≤ oldPressure k u s i := by
  by_cases hi : i.val < middle k
  · exact h ⟨i.val, hi.trans_le hN.ge⟩
  · rw [← oldPressure_rev hk]
    exact h ⟨i.rev.val, by rw [Fin.val_rev]; omega⟩

#print axioms state_gap_rev
#print axioms state_link_rev
#print axioms stiffness_rev
#print axioms oldPressure_rev
#print axioms stress_rev
#print axioms left_extend

end HK.Wire.Plan
