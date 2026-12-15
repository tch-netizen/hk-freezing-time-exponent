import Challenge
import Weighted
import Plan

/-! Reflection of the actual weighted-site evolution. These identities do not
require any assumption on the graph or on the number of switches so far. -/

namespace HK.Wire.Plan

variable {k : ℕ}

def centre (k : ℕ) : Fin (size k) := ⟨middle k, by unfold size; omega⟩

theorem centre_rev (k : ℕ) : (centre k).rev = centre k := by
  apply Fin.ext
  rw [Fin.val_rev]
  change 2 * middle k + 1 - (middle k + 1) = middle k
  omega

theorem weights_rev (k : ℕ) (i : Fin (size k)) :
    weights k i.rev = weights k i := by
  have hi := i.isLt
  unfold size at hi
  unfold weights
  rw [Fin.val_rev]
  have hs : size k = 2 * middle k + 1 := rfl
  congr 1
  omega

theorem gap_rev (k j : ℕ) (hj : j < 2 * middle k) :
    gap k (2 * middle k - 1 - j) = gap k j := by
  have he : min (2 * middle k - 1 - j)
      (2 * middle k - 1 - (2 * middle k - 1 - j)) =
      min j (2 * middle k - 1 - j) := by omega
  unfold gap
  rw [he]

theorem initial_rev_sum (k : ℕ) (i : Fin (size k)) :
    initial k i + initial k i.rev =
      ∑ j ∈ Finset.range (2 * middle k), gap k j := by
  have hi := i.isLt
  unfold size at hi
  have hr : i.rev.val = 2 * middle k - i.val := by
    rw [Fin.val_rev]
    have hs : size k = 2 * middle k + 1 := rfl
    omega
  rw [initial, initial, hr, ← Finset.sum_range_add_sum_Ico (gap k)
    (by omega : i.val ≤ 2 * middle k)]
  apply congrArg ((∑ j ∈ Finset.range i.val, gap k j) + ·)
  refine Finset.sum_bij (fun j _ => 2 * middle k - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Ico]
    dsimp only
    omega
  · intro a ha b hb he
    rw [Finset.mem_range] at ha hb
    dsimp only at he
    omega
  · intro j hj
    rw [Finset.mem_Ico] at hj
    refine ⟨2 * middle k - 1 - j, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    exact (gap_rev k j (by omega)).symm

theorem initial_rev (k : ℕ) (i : Fin (size k)) :
    initial k i + initial k i.rev = 2 * initial k (centre k) := by
  have hc := initial_rev_sum k (centre k)
  rw [centre_rev] at hc
  rw [initial_rev_sum, ← hc, two_mul]

theorem heard_rev {x : Fin (size k) → ℝ} {C : ℝ}
    (hx : ∀ i, x i + x i.rev = C) (R : ℝ) (i j : Fin (size k)) :
    j.rev ∈ heard R x i.rev ↔ j ∈ heard R x i := by
  have he : x j.rev - x i.rev = -(x j - x i) := by
    linarith only [hx i, hx j]
  simp only [heard, Finset.mem_filter, Finset.mem_univ, he, abs_neg]

private theorem heard_sum_rev {x : Fin (size k) → ℝ} {C : ℝ}
    (hx : ∀ i, x i + x i.rev = C) (R : ℝ) (i : Fin (size k))
    (f : Fin (size k) → ℝ) :
    (∑ j ∈ heard R x i.rev, f j) = ∑ j ∈ heard R x i, f j.rev := by
  symm
  refine Finset.sum_bij (fun j _ => j.rev) ?_ ?_ ?_ ?_
  · exact fun j hj => (heard_rev hx R i j).mpr hj
  · exact fun _ _ _ _ he => Fin.rev_injective he
  · intro j hj
    refine ⟨j.rev, ?_, Fin.rev_rev j⟩
    exact (heard_rev hx R i j.rev).mp (by rwa [Fin.rev_rev])
  · exact fun _ _ => rfl

theorem siteMean_rev (hk : 0 < k) {R : ℝ} (hR : 0 < R)
    {x : Fin (size k) → ℝ} {C : ℝ} (hx : ∀ i, x i + x i.rev = C)
    (i : Fin (size k)) :
    siteMean (weights k) R x i + siteMean (weights k) R x i.rev = C := by
  have hpos : 0 < ∑ j ∈ heard R x i, (weights k j : ℝ) := by
    apply Finset.sum_pos (fun j _ => Nat.cast_pos.mpr (weights_pos hk j))
    exact ⟨i, by simp [heard, hR.le]⟩
  have h₁ := site_drift (weights_pos hk) hR x i
  have h₂ := site_drift (weights_pos hk) hR x i.rev
  rw [heard_sum_rev hx R i, heard_sum_rev hx R i] at h₂
  simp only [weights_rev] at h₂
  have hz : (∑ j ∈ heard R x i, (weights k j : ℝ) * (x j - x i)) +
      (∑ j ∈ heard R x i, (weights k j : ℝ) * (x j.rev - x i.rev)) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    rw [← mul_add, show x j - x i + (x j.rev - x i.rev) = 0 by
      linarith only [hx i, hx j], mul_zero]
  rw [← h₁, ← h₂, ← mul_add] at hz
  linarith only [hx i, (mul_eq_zero.mp hz).resolve_left hpos.ne']

theorem evolve_rev (hk : 0 < k) {R : ℝ} (hR : 0 < R)
    (t : ℕ) (i : Fin (size k)) :
    evolve (weights k) R (initial k) t i +
      evolve (weights k) R (initial k) t i.rev = 2 * initial k (centre k) := by
  induction t generalizing i with
  | zero => exact initial_rev k i
  | succ t ih =>
    rw [evolve]
    exact siteMean_rev hk hR ih i

theorem centre_fixed (hk : 0 < k) {R : ℝ} (hR : 0 < R) (t : ℕ) :
    evolve (weights k) R (initial k) t (centre k) = initial k (centre k) := by
  have h := evolve_rev hk hR t (centre k)
  rw [centre_rev] at h
  linarith only [h]

theorem velocity_rev (hk : 0 < k) {R : ℝ} (hR : 0 < R)
    (t : ℕ) (i : Fin (size k)) :
    evolve (weights k) R (initial k) (t+1) i.rev -
      evolve (weights k) R (initial k) t i.rev =
      -(evolve (weights k) R (initial k) (t+1) i -
        evolve (weights k) R (initial k) t i) := by
  linarith only [evolve_rev hk hR t i, evolve_rev hk hR (t+1) i]

theorem centre_velocity (hk : 0 < k) {R : ℝ} (hR : 0 < R) (t : ℕ) :
    evolve (weights k) R (initial k) (t+1) (centre k) -
      evolve (weights k) R (initial k) t (centre k) = 0 := by
  rw [centre_fixed hk hR, centre_fixed hk hR, sub_self]

#print axioms centre_rev
#print axioms weights_rev
#print axioms gap_rev
#print axioms initial_rev_sum
#print axioms initial_rev
#print axioms heard_rev
#print axioms siteMean_rev
#print axioms evolve_rev
#print axioms centre_fixed
#print axioms velocity_rev
#print axioms centre_velocity

end HK.Wire.Plan
