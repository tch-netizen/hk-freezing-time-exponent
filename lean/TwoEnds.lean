import Challenge
import Budget
import Reduction
import Mathlib.Data.Nat.Sqrt

namespace HK

variable {n : ℕ} {R : ℝ} {x : Profile n} {T : ℕ}

/-- Times t with t+2 strictly before T and a bottleneck at each end. -/
noncomputable def doubleEnds (R : ℝ) (x : Profile n) (T M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (T-2)).filter fun t =>
    Bottleneck R (trajectory R x t) M ∧ Bottleneck R (-(trajectory R x t)) M

theorem mem_doubleEnds (R : ℝ) (x : Profile n) (T M t : ℕ) :
    t ∈ doubleEnds R x T M ↔ t+2 < T ∧
      Bottleneck R (trajectory R x t) M ∧ Bottleneck R (-(trajectory R x t)) M := by
  classical
  simp only [doubleEnds, Finset.mem_filter, Finset.mem_range]
  exact and_congr_left' (by omega)

theorem doubleEnds_subset (R : ℝ) (x : Profile n) (T M : ℕ) :
    doubleEnds R x T M ⊆ Finset.range T := by
  intro t h
  have := ((mem_doubleEnds R x T M t).mp h).1
  exact Finset.mem_range.mpr (by omega)

/-- All but a controlled number of rounds have simultaneous bottlenecks. -/
theorem two_end_bound (hn : 0 < n) (hR : 0 < R) (ht : FirstFreeze R x T) (M : ℕ) :
    T ≤ (doubleEnds R x T M).card + 138*n*(n + M*(M+1)) + 2 := by
  classical
  by_cases ht2 : T ≤ 2
  · omega
  let I := Finset.range (T-2)
  let L := I.filter fun t => ¬ Bottleneck R (trajectory R x t) M
  let U := I.filter fun t => ¬ Bottleneck R (trajectory R (-x) t) M
  have hl := count_exceptions hn hR ht (M := M) (K := T-2) (by omega)
    L (Finset.filter_subset _ _) (fun _ h => (Finset.mem_filter.mp h).2)
  have hu := count_exceptions hn hR (reflect_first ht) (M := M) (K := T-2) (by omega)
    U (Finset.filter_subset _ _) (fun _ h => (Finset.mem_filter.mp h).2)
  have hsub : I ⊆ doubleEnds R x T M ∪ (L ∪ U) := by
    intro t hi
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h₁ : Bottleneck R (trajectory R x t) M
    · by_cases h₂ : Bottleneck R (trajectory R (-x) t) M
      · rw [reflect_trajectory] at h₂
        exact Or.inl (Finset.mem_filter.mpr ⟨hi, h₁, h₂⟩)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hi, h₂⟩))
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hi, h₁⟩))
  have hx := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hy := Finset.card_union_le L U
  have hi : I.card = T-2 := Finset.card_range _
  have he : 138*n*(n + M*(M+1)) = 2*(69*n*(n + M*(M+1))) := by ring
  omega

theorem two_end_quadratic (hn : 0 < n) (hR : 0 < R) (ht : FirstFreeze R x T) :
    T ≤ (doubleEnds R x T (Nat.sqrt n)).card + 416*n^2 := by
  have hh : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hle : Nat.sqrt n ≤ n := Nat.sqrt_le_self _
  have hs : n + Nat.sqrt n*(Nat.sqrt n+1) ≤ 3*n := by
    rw [mul_add, mul_one]
    omega
  have hc := Nat.mul_le_mul_left (138*n) hs
  have hone := Nat.one_le_pow 2 n hn
  have he : 138*n*(3*n) = 414*n^2 := by ring
  have := two_end_bound hn hR ht (Nat.sqrt n)
  omega

/-- The remaining uniform quadratic estimate concerns a specified subset
of actual trajectory times. It has the same quantifiers on every input. -/
def DoubleEndBound : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ R : ℝ, 0 < R → ∀ x : Profile n,
    ∀ T : ℕ, FirstFreeze R x T → (doubleEnds R x T (Nat.sqrt n)).card ≤ C*n^2

theorem statement_iff_double : Statement ↔ DoubleEndBound := by
  constructor
  · rintro ⟨C, _, h⟩
    refine ⟨C, ?_⟩
    intro n hn R hR x T ht
    obtain ⟨t, hl, hfix⟩ := h n hn R hR x
    have hm : T ≤ t := le_of_not_gt fun hu => ht.2 t hu hfix
    have hc := Finset.card_le_card (doubleEnds_subset R x T (Nat.sqrt n))
    rw [Finset.card_range] at hc
    exact hc.trans (hm.trans hl)
  · rintro ⟨C, h⟩
    refine ⟨C+416, by omega, ?_⟩
    intro n hn R hR x
    obtain ⟨T, ht, _⟩ := first_by hR x
    refine ⟨T, ?_, ht.1⟩
    rw [add_mul]
    exact (two_end_quadratic hn hR ht).trans (Nat.add_le_add_right (h n hn R hR x T ht) _)

theorem exact_iff_double : ExactQuadratic ↔ DoubleEndBound :=
  exact_quadratic_iff.trans statement_iff_double

#print axioms mem_doubleEnds
#print axioms doubleEnds_subset
#print axioms two_end_bound
#print axioms two_end_quadratic
#print axioms statement_iff_double
#print axioms exact_iff_double

end HK
