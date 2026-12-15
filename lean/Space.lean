import Challenge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HK

/-- Each initial label contributes the distance covered in its own
interval of radius twice the confidence radius. -/
noncomputable def travel {n : ℕ} (R : ℝ) (x : Profile n) (u : ℝ) : ℝ :=
  ∑ i : Fin n, min (4*R) (max 0 (u - x i + 2*R))

variable {n : ℕ} {R : ℝ}

theorem travel_range (hR : 0 < R) (x : Profile n) (u : ℝ) :
    0 ≤ travel R x u ∧ travel R x u ≤ 4*n*R := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => le_min (by linarith) (le_max_left _ _)
  calc
    travel R x u ≤ ∑ _ : Fin n, 4*R :=
      Finset.sum_le_sum fun _ _ => min_le_left _ _
    _ = 4*n*R := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring

theorem travel_mono (R : ℝ) (x : Profile n) {u v : ℝ} (huv : u ≤ v) :
    travel R x u ≤ travel R x v := by
  apply Finset.sum_le_sum
  intro j _
  exact min_le_min le_rfl (max_le_max le_rfl (by linarith))

/-- A vacant closed interval of radius R stays vacant. An agent on
one side can only average opinions on that same side. -/
private theorem gap_step (hR : 0 < R) (y : Profile n) (u : ℝ)
    (hempty : ∀ j, y j < u - R ∨ u + R < y j) (i : Fin n) :
    step R y i < u - R ∨ u + R < step R y i := by
  have nonempty : (neighbors R y i).Nonempty := ⟨i, by simp [neighbors, hR.le]⟩
  have pos : 0 < ((neighbors R y i).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr nonempty)
  rcases hempty i with hi | hi
  · left
    rw [step, div_lt_iff₀ pos, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_lt_sum_of_nonempty nonempty
    intro j hj
    have hji := (abs_sub_le_iff.mp (Finset.mem_filter.mp hj).2).1
    exact (hempty j).resolve_right (by linarith)
  · right
    rw [step, lt_div_iff₀ pos, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_lt_sum_of_nonempty nonempty
    intro j hj
    have hji := (abs_sub_le_iff.mp (Finset.mem_filter.mp hj).2).2
    exact (hempty j).resolve_left (by linarith)

/-- Every attained opinion lies within R of at least one initial opinion. -/
theorem near_initial (hR : 0 < R) (x : Profile n) (t : ℕ) (i : Fin n) :
    ∃ j, |trajectory R x t i - x j| ≤ R := by
  let u := trajectory R x t i
  by_contra! h
  have hg : ∀ s j, trajectory R x s j < u - R ∨ u + R < trajectory R x s j := by
    intro s
    induction s with
    | zero =>
      intro j
      change x j < u - R ∨ u + R < x j
      have hj : R < |u - x j| := h j
      by_contra! he
      exact hj.not_le (abs_sub_le_iff.mpr ⟨by linarith [he.1], by linarith [he.2]⟩)
    | succ s ih => exact gap_step hR _ u ih
  have hi : u < u - R ∨ u + R < u := hg t i
  rcases hi with hi | hi <;> linarith

/-- An advance of at most R from an attained opinion has its full
length counted by at least one of the initial labels. -/
theorem travel_progress (hR : 0 < R) (x : Profile n) (t : ℕ) (i : Fin n)
    (v d : ℝ) (hd : 0 ≤ d) (hr : d ≤ R) (h : trajectory R x t i + d ≤ v) :
    travel R x (trajectory R x t i) + d ≤ travel R x v := by
  obtain ⟨k, hk⟩ := near_initial hR x t i
  obtain ⟨hk₁, hk₂⟩ := abs_sub_le_iff.mp hk
  let u := trajectory R x t i
  let f (z : ℝ) (j : Fin n) := min (4*R) (max 0 (z - x j + 2*R))
  have hpoint (j : Fin n) : f u j + (if j = k then d else 0) ≤ f v j := by
    by_cases hj : j = k
    · subst j
      have hlow : 0 ≤ u - x k + 2*R := by dsimp [u]; linarith
      have hhigh : u - x k + 2*R + d ≤ 4*R := by dsimp [u]; linarith
      simp only [f, if_true, max_eq_right hlow, min_eq_right (show u - x k + 2*R ≤ 4*R by
        linarith)]
      exact le_min hhigh (le_max_of_le_right (by dsimp [u]; linarith))
    · rw [if_neg hj, add_zero]
      exact min_le_min le_rfl (max_le_max le_rfl (by dsimp [u]; linarith))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpoint j)
  have hsingle : (∑ j : Fin n, if j = k then d else 0) = d := by
    rw [Finset.sum_eq_single k]
    · simp
    · exact fun j _ hj => if_neg hj
    · simp
  rw [Finset.sum_add_distrib, hsingle] at hs
  exact hs

#print axioms travel_range
#print axioms travel_mono
#print axioms near_initial
#print axioms travel_progress

end HK
