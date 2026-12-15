import Challenge
import Weighted
import CubicTransfer

/-! An integer subfamily of the construction in CUBIC_ARGUMENT.md.
The index k is the number of switches available on each half. -/

noncomputable section
namespace HK.Wire.Plan

def q : ℕ := 1000000000000
def d : ℕ := 1500000000000
def c : ℕ := 2000000000000
def padScale : ℕ := q^120
def crowdScale : ℕ := 1000*q*padScale
def crowd (k : ℕ) := crowdScale*k
def pads (k : ℕ) := padScale*k
def middle (k : ℕ) := 8+2*pads k+4*k
def size (k : ℕ) := 2*middle k+1

def leftMass (k i : ℕ) : ℕ :=
  if i = 0 then crowd k else
  if i = 2 then q else
  if i = 3 ∨ i = 5 then 2 else
  if i = 4 then 750000000000 else
  if i = 6 then 1250000000000 else
  if i % 2 = 1 then 1 else
  if 8+2*pads k ≤ i ∧ i < middle k ∧ (i - (8+2*pads k)) % 4 = 0 then c else d

/-- Reflect about the site with index middle k, counting that site once. -/
def weights (k : ℕ) (i : Fin (size k)) : ℕ :=
  leftMass k (min i.val (2*middle k-i.val))

def gap (k i : ℕ) : ℝ :=
  let j := min i (2*middle k-1-i)
  let F := if j ≤ 1 then (q:ℝ)-1/(crowd k : ℝ) else (q:ℝ)+1/(crowd k : ℝ)^2
  F / ((leftMass k j : ℝ) * (leftMass k (j+1) : ℝ))

def initial (k : ℕ) (i : Fin (size k)) : ℝ :=
  ∑ j ∈ Finset.range i.val, gap k j

def population (k : ℕ) := ∑ i, weights k i

theorem first_gap (k : ℕ) (i j : Fin (size k)) (h : j.val = i.val+1) :
    initial k j - initial k i = gap k i.val := by
  rw [initial, initial, h, Finset.sum_range_succ, add_sub_cancel_left]

theorem left_mass_pos {k : ℕ} (hk : 0 < k) (i : ℕ) : 0 < leftMass k i := by
  have hq : 0 < q := by decide
  have hm : 0 < crowd k := by
    unfold crowd crowdScale padScale
    positivity
  unfold leftMass
  split_ifs <;> first | exact hm | decide

theorem weights_pos {k : ℕ} (hk : 0 < k) (i : Fin (size k)) : 0 < weights k i :=
  left_mass_pos hk _

private theorem interior_mass (k i : ℕ) (hi : i ≠ 0) : leftMass k i ≤ 2*q := by
  unfold leftMass
  rw [if_neg hi]
  split_ifs <;> decide

def factor := (17+2*(2*padScale+4))*(2*q)+2*crowdScale

theorem factor_pos : 0 < factor := by
  have hq : 0 < q := by decide
  unfold factor
  positivity

theorem population_bound {k : ℕ} (hk : 0 < k) :
    0 < population k ∧ population k ≤ factor*k := by
  let a : Fin (size k) := ⟨0, by unfold size; omega⟩
  let b : Fin (size k) := ⟨2*middle k, by unfold size; omega⟩
  have hsize : size k ≤ (17 + 2*(2*padScale+4))*k := by
    unfold size middle pads
    nlinarith
  have heach (i : Fin (size k)) :
      weights k i ≤ 2*q + (if i = a then crowd k else 0) +
        (if i = b then crowd k else 0) := by
    by_cases hi : i = a
    · subst i
      rw [if_pos rfl]
      have he : weights k a = crowd k := by simp [weights, a, leftMass]
      rw [he]
      omega
    by_cases hj : i = b
    · subst i
      rw [if_pos rfl]
      have he : weights k b = crowd k := by simp [weights, b, leftMass]
      rw [he]
      omega
    have h₁ : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have h₂ : i.val ≠ 2*middle k := fun h => hj (Fin.ext h)
    have h₃ := i.isLt
    unfold size at h₃
    rw [if_neg hi, if_neg hj, add_zero, add_zero]
    exact interior_mass k _ (by omega)
  constructor
  · exact Finset.sum_pos (fun i _ => weights_pos hk i) ⟨a, Finset.mem_univ a⟩
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => heach i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
  unfold population factor
  unfold crowd at hs
  nlinarith only [hs, Nat.mul_le_mul_right (2*q) hsize]

/-- Sufficient site-level obligation on this explicit family. -/
def Delay : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k → ∀ t : ℕ, 2*t ≤ k^3 →
    evolve (weights k) 1 (initial k) (t+1) ≠ evolve (weights k) 1 (initial k) t

theorem of_delay (h : Delay) : GrowthExponent 3 ∧ ¬ Statement := by
  obtain ⟨K,h⟩ := h
  apply cubic_transfer (K := K) factor_pos (show 0 < 2 by decide)
  intro k hk hpos
  obtain ⟨hn, hle⟩ := population_bound hpos
  refine ⟨population k, hn, hle, 1, zero_lt_one, expand (weights k) (initial k), ?_⟩
  intro t ht hfix
  exact h k hk hpos t ht ((frozen_expand (weights_pos hpos) 1 (initial k) t).mp hfix)

#print axioms first_gap
#print axioms left_mass_pos
#print axioms weights_pos
#print axioms factor_pos
#print axioms population_bound
#print axioms of_delay

end HK.Wire.Plan
end
