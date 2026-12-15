import Challenge
import Progress
import Prefix
import Cross

namespace HK

variable {n : ℕ} {R : ℝ} {x : Profile n} {a b c : Fin n}

/-- Conditions on one end at a single round. The first neighbourhood is
unchanged as a set of labels. The crossing count refers to the old state. -/
def Bottleneck (R : ℝ) (x : Profile n) (M : ℕ) : Prop :=
  ∃ a : Fin n, Front R x a ∧ Front R (step R x) a ∧
    neighbors R x a = neighbors R (step R x) a ∧ M < mass (step R x) a ∧
    4 * (n + M*(M+1)) * crossings R x a < n^2

private theorem transfer_front {y : Profile n} (hb : Front R y b) (he : y a = y b) :
    Front R y a ∧ mass y a = mass y b := by
  have h : neighbors R y a = neighbors R y b := by simp [neighbors, he]
  constructor
  · unfold Front Active
    rw [he, h]
    exact hb
  · simp [mass, he]

/-- Unless an end satisfies all the restrictions, it must gain a prefix
label or advance by a controlled distance over the two rounds. -/
theorem bottleneck_or_progress (hR : 0 < R) (ha : Front R x a)
    (hb : Front R (step R x) b) (hc : Front R (step R (step R x)) c) (M : ℕ)
    (hs : 8*((n:ℝ) + M*((M:ℝ)+1)) * (step R (step R x) c - x a) < R)
    (hg : prefixSet R (step R x) b ⊆ prefixSet R x a) :
    Bottleneck R x M := by
  classical
  let y := step R x
  let z := step R y
  let D : ℝ := 8*((n:ℝ) + M*((M:ℝ)+1))
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  have hn0 : 0 < (n:ℝ) := by linarith
  have h₁ : x a ≤ y a := front_increases hR ha
  have h₂ : y a ≤ y b := next_front hR ha hb
  have h₃ : y b ≤ z b := front_increases hR hb
  have h₄ : z b ≤ z c := next_front hR hb hc
  have hd : 8*(n:ℝ) ≤ D := by
    unfold D
    linarith only [show 0 ≤ (M:ℝ)*((M:ℝ)+1) by positivity]
  have hD : 0 < D := by linarith
  change D * (z c - x a) < R at hs
  have htot := h₂.trans (h₃.trans h₄)
  have hsmall : 2*(n:ℝ)*(z c - x a) < R := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith : 2*(n:ℝ) ≤ D)
      (sub_nonneg.mpr (h₁.trans htot))) hs
  have hstep : (n:ℝ)*(y a-x a) < R/2 := by
    linarith only [hsmall, mul_le_mul_of_nonneg_left htot hn0.le]
  have hs' : y a - x a < R/2 := by
    nlinarith only [hstep, mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr h₁)]
  have he : y a = y b := by
    apply h₂.eq_of_not_lt
    intro hlt
    have hh : R ≤ 2*(n:ℝ)*(y b - y a) := front_gap hR ha hs' b hlt
    exact hsmall.not_le (hh.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (h₃.trans h₄) h₁) (by positivity)))
  obtain ⟨ha', hm⟩ := transfer_front hb he
  refine ⟨a, ha, ha', ?_, ?_, ?_⟩
  · refine Finset.Subset.antisymm (carry hR ha (hstep.trans (by linarith))) ?_
    intro j hj
    by_contra h
    have hnew := prefix_gain hR ha hb he (Finset.mem_sdiff.mpr ⟨hj, h⟩)
    exact (Finset.mem_sdiff.mp hnew).2 (hg (Finset.mem_sdiff.mp hnew).1)
  · rw [hm]
    exact lt_of_not_ge fun h => hs.not_le (two_round_progress hR ha hb hc h)
  · have hcross : (crossings R x a:ℝ) * R ≤ 2*(n:ℝ)^2*(z a - y a) :=
      cross_bound hR ha hstep
    have hza : z a ≤ z c := next_front hR ha' hc
    have hcz := mul_le_mul_of_nonneg_left (sub_le_sub hza h₁)
      (show 0 ≤ 2*(n:ℝ)^2 by positivity)
    have hu := mul_le_mul_of_nonneg_left (hcross.trans hcz) hD.le
    have hv := mul_lt_mul_of_pos_left hs (show 0 < 2*(n:ℝ)^2 by positivity)
    have hw : 4*((n:ℝ) + M*((M:ℝ)+1))*(crossings R x a:ℝ) < (n:ℝ)^2 := by
      apply lt_of_mul_lt_mul_right _ hR.le
      unfold D at hu hv
      linarith only [hu, hv]
    exact_mod_cast hw

#print axioms bottleneck_or_progress

end HK
