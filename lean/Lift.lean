import Challenge
import SiteStep
import Update
import Mathlib.Tactic.Positivity

namespace HK.Barrier

/-- An agent at the extra site sees only agents there, including itself.
The argument needs no prescribed number of extra agents. -/
private theorem extra_fixed {k n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (p : Fin n → ℕ) (hp : ∀ j : Fin n, p j ≤ k+3) (x : ℕ → ℝ)
    (hinc : ∀ i : ℕ, i ≤ k+1 → x i < x (i+1))
    (hfar : ∀ i : ℕ, k+2 < i → R < x i - x (k+2))
    (j : Fin n) (hj : k+2 < p j) :
    x (p j) = HK.step R (fun a => x (p a)) j := by
  have hm : ∀ u v : ℕ, u ≤ v → v ≤ k+2 → x u ≤ x v := by
    intro u v huv
    induction v, huv using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ v _ ih =>
      intro hv
      exact (ih (by omega)).trans (hinc v (by omega)).le
  let s := HK.neighbors R (fun a => x (p a)) j
  have hjmem : j ∈ s := by simp [s, HK.neighbors, hR]
  have hc : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨j, hjmem⟩).ne'
  change x (p j) = (∑ a ∈ s, x (p a)) / (s.card : ℝ)
  rw [eq_div_iff hc, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro a ha
  have hdist : |x (p a) - x (p j)| ≤ R := (Finset.mem_filter.mp ha).2
  have hpa : k+2 < p a := by
    by_contra! h
    linarith only [hm (p a) (k+2) h le_rfl, hfar (p j) hj,
      (abs_sub_le_iff.mp hdist).2]
  exact congrArg x (show p j = p a from by
    have := hp j
    have := hp a
    omega)

#print axioms extra_fixed

/-- Lift one actual labelled averaging step to the sites. The right endpoint
moves inward, preserving separation from every unused or extra site. -/
theorem lift_step {k n : ℕ} (hk : 3 ≤ k) (p : Fin n → ℕ)
    (hf : ∀ i : ℕ, i ≤ k+2 → (Finset.univ.filter fun j => p j = i).card =
      (if i = 0 ∨ i = k+2 then k else 1))
    (hp : ∀ j : Fin n, p j ≤ k+3)
    (x : ℕ → ℝ)
    (hgeo : (∀ i : ℕ, i ≤ k+1 → x i < x (i+1) ∧ x (i+1)-x i ≤ 4*(k:ℝ)^3) ∧
      (∀ i : ℕ, i ≤ k → 4*(k:ℝ)^3 < x (i+2)-x i))
    (hfar : ∀ i : ℕ, k+2 < i → 4*(k:ℝ)^3 < x i - x (k+2)) :
    ∃ y : ℕ → ℝ,
      (∀ j : Fin n, y (p j) = HK.step (4*(k:ℝ)^3) (fun a => x (p a)) j) ∧
      Update k x y ∧
      (∀ i : ℕ, k+2 < i → 4*(k:ℝ)^3 < y i - y (k+2)) ∧
      x 0 < y 0 := by
  let s := fun i : ℕ => Finset.univ.filter fun a => |x (p a) - x i| ≤ 4*(k:ℝ)^3
  let y := fun i : ℕ => if i ≤ k+2 then
    (∑ a ∈ s i, x (p a)) / ((s i).card : ℝ) else x i
  have hy : ∀ j : Fin n, y (p j) = HK.step (4*(k:ℝ)^3) (fun a => x (p a)) j := by
    intro j
    by_cases hj : p j ≤ k+2
    · simp only [y, if_pos hj]
      rfl
    · simp only [y, if_neg hj]
      exact extra_fixed (by positivity) p hp x (fun i hi => (hgeo.1 i hi).1)
        hfar j (lt_of_not_ge hj)
  have u := site_step hk p hf x y hgeo hfar hy
  have hd : 0 < (k:ℝ)+1 := by positivity
  refine ⟨y, hy, u, ?_, ?_⟩
  · have hr : y (k+2) ≤ x (k+2) := by
      rw [u.right, div_le_iff₀ hd]
      linarith only [(hgeo.1 (k+1) le_rfl).1]
    intro i hi
    have he : y i = x i := if_neg (not_le.mpr hi)
    rw [he]
    exact (hfar i hi).trans_le (sub_le_sub_left hr _)
  · rw [u.left, lt_div_iff₀ hd]
    linarith only [(hgeo.1 0 (by omega)).1]

#print axioms lift_step

end HK.Barrier
