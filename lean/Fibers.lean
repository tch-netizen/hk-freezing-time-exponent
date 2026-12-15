import Challenge
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace HK.Barrier

/-- Assign agents to two blocks of size k with k + 1 singleton labels
between them. Surplus agents receive a separate label. -/
theorem exists_fibers {n k : ℕ} (hk : 3 ≤ k) (hn : 3*k+1 ≤ n) :
    ∃ p : Fin n → ℕ,
      (∀ i : ℕ, i ≤ k+2 →
        (Finset.univ.filter fun j => p j = i).card =
          (if i = 0 ∨ i = k+2 then k else 1)) ∧
      (∀ j : Fin n, p j ≤ k+3) := by
  let p : Fin n → ℕ := fun j =>
    if j.val < k then 0
    else if j.val ≤ 2*k then j.val - k + 1
    else if j.val ≤ 3*k then k+2 else k+3
  refine ⟨p, ?_, ?_⟩
  · intro i hi
    let start := if i = 0 then 0 else k + i - 1
    let len := if i = 0 ∨ i = k+2 then k else 1
    have hend : start + len ≤ n := by
      dsimp [start, len]
      split_ifs <;> omega
    have hf (j : Fin n) :
        j ∈ Finset.univ.filter (fun j => p j = i) ↔
          start ≤ j.val ∧ j.val < start + len := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp [p, start, len]
      split_ifs <;> omega
    change _ = len
    rw [← Finset.card_range len]
    refine Finset.card_bij (fun j _ => j.val - start) ?_ ?_ ?_
    · intro j hj
      rw [hf] at hj
      rw [Finset.mem_range]
      change j.val - start < len
      omega
    · intro j hj l hl he
      change j.val - start = l.val - start at he
      rw [hf] at hj hl
      apply Fin.ext
      omega
    · intro a ha
      rw [Finset.mem_range] at ha
      refine ⟨⟨start + a, by omega⟩, ?_, ?_⟩
      · rw [hf]
        dsimp
        omega
      · dsimp
        omega
  · intro j
    dsimp [p]
    split_ifs <;> omega

#print axioms exists_fibers

end HK.Barrier
