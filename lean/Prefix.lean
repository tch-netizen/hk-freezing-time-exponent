import Challenge
import Front
import Spread
import Progress
import Inactivity

namespace HK

/-- All labels up to the right endpoint of the confidence interval,
including any earlier inactive labels. -/
noncomputable def prefixSet {n : ℕ} (R : ℝ) (x : Profile n) (a : Fin n) :=
  Finset.univ.filter fun i => x i ≤ x a + R

variable {n : ℕ} {R : ℝ} {x : Profile n} {a b : Fin n}

private theorem prefix_mem (R : ℝ) (x : Profile n) (a j : Fin n) :
    j ∈ prefixSet R x a ↔ x j ≤ x a + R := by
  simp [prefixSet]

/-- A label leaving the prefix also leaves the old front's neighborhood. -/
theorem prefix_loss (hR : 0 < R) (ha : Front R x a) (hb : Front R (step R x) b) :
    prefixSet R x a \ prefixSet R (step R x) b ⊆
      neighbors R x a \ neighbors R (step R x) a := by
  intro j hj
  rw [Finset.mem_sdiff, prefix_mem, prefix_mem] at hj
  rw [Finset.mem_sdiff, mem_iff, mem_iff]
  have hstep := next_front hR ha hb
  have hle : x a ≤ x j := by
    by_contra! hlt
    have hfix := inactive_step hR (show ¬ Active R x j from
      fun h => hlt.not_le (ha.2 j h))
    exact hj.2 (by linarith only [hlt, hfix, front_increases hR ha, hstep, hR])
  refine ⟨⟨by linarith only [hj.1], by linarith only [hle, hR]⟩, ?_⟩
  exact fun h => hj.2 (by linarith only [h.1, hstep])

/-- When the old front remains at the new front opinion, a new neighbor
must come from beyond the previous right endpoint. -/
theorem prefix_gain (hR : 0 < R) (ha : Front R x a) (hb : Front R (step R x) b)
    (he : step R x a = step R x b) :
    neighbors R (step R x) a \ neighbors R x a ⊆
      prefixSet R (step R x) b \ prefixSet R x a := by
  intro j hj
  rw [Finset.mem_sdiff, mem_iff, mem_iff] at hj
  rw [Finset.mem_sdiff, prefix_mem, prefix_mem]
  have hstep := next_front hR ha hb
  refine ⟨by linarith only [hj.1.1, hstep], ?_⟩
  intro hold
  apply hj.2
  refine ⟨by linarith only [hold], ?_⟩
  by_contra! hlt
  have hfix := inactive_step hR (show ¬ Active R x j from
    fun h => by linarith only [ha.2 j h, hlt, hR])
  have hmem : j ∈ neighbors R (step R x) b := by
    rw [mem_iff, ← he]
    exact hj.1
  linarith only [hfix, front_le hb j hmem, hstep, front_increases hR ha, hlt, hR]

#print axioms prefix_loss
#print axioms prefix_gain

end HK
