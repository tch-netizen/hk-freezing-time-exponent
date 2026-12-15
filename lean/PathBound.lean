import Challenge
import StagePulse

namespace HK.Wire.Plan

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- A prescribed walk contributes one nonnegative summand to the matrix
power, without requiring any of its visited labels to be distinct. -/
private theorem extend_walk (hp : ∀ i j, 0 ≤ A i j) (i a b : Fin n) (t : ℕ)
    {r : ℝ} (hr : 0 ≤ r) (hi : r ≤ A i a) (ha : r^t ≤ (A^t) a b) :
    r^(t+1) ≤ (A^(t+1)) i b := by
  rw [pow_succ', pow_succ', Matrix.mul_apply]
  exact (mul_le_mul hi ha (pow_nonneg hr _) (hp i a)).trans
    (Finset.single_le_sum (f := fun j => A i j * (A^t) j b)
      (fun j _ => mul_nonneg (hp i j) (power_entry_nonneg hp t j b))
      (Finset.mem_univ a))

/-- The three-step route from the next target gap to the source and
its four-step version obtained by first staying at the target. -/
theorem path_bounds (hp : ∀ i j, 0 ≤ A i j) (i a b g : Fin n)
    (hii : 1/(8*(q:ℝ)) ≤ A i i)
    (hia : 1/(8*(q:ℝ)) ≤ A i a)
    (hab : 1/(8*(q:ℝ)) ≤ A a b)
    (hbg : 1/(8*(q:ℝ)) ≤ A b g) :
    1/(8*(q:ℝ))^4 ≤ (A^3) i g ∧ 1/(8*(q:ℝ))^4 ≤ (A^4) i g := by
  let r : ℝ := 1/(8*(q:ℝ))
  have hr : 0 ≤ r := by unfold r; positivity
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by decide)
  have hr1 : r ≤ 1 :=
    (div_le_one (show (0:ℝ) < 8*(q:ℝ) by linarith)).mpr (by linarith)
  have h1 : r^1 ≤ (A^1) b g := by simpa only [pow_one] using hbg
  have h2 := extend_walk hp a b g 1 hr hab h1
  have h3 := extend_walk hp i a g 2 hr hia h2
  have h4 := extend_walk hp i i g 3 hr hii h3
  have h43 : r^4 ≤ r^3 := by
    rw [show 4 = 3+1 by decide, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr _) hr1
  have he : 1/(8*(q:ℝ))^4 = r^4 := by rw [show r = 1/(8*(q:ℝ)) from rfl, div_pow, one_pow]
  rw [he]
  exact ⟨h43.trans h3, h4⟩

private theorem strict_average {c : ℝ} {x : Fin n → ℝ}
    (a : Fin n) (hp : ∀ b, 0 ≤ A a b) (hrow : (∑ b, A a b) = 1)
    (hgt : ∀ b, 0 < A a b → c < x b) :
    c < ∑ b, A a b * x b := by
  have hex : ∃ b, 0 < A a b := by
    by_contra! hz
    have hneg : (∑ b, A a b) ≤ 0 := Finset.sum_nonpos fun b _ => hz b
    linarith only [hneg, hrow]
  obtain ⟨b,hb⟩ := hex
  calc
    c = ∑ j, A a j * c := by rw [← Finset.sum_mul, hrow, one_mul]
    _ < _ := by
      apply Finset.sum_lt_sum
      · intro j _
        rcases (hp j).eq_or_lt with hj | hj
        · rw [← hj, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hgt j hj).le hj.le
      · exact ⟨b, Finset.mem_univ _, mul_lt_mul_of_pos_left (hgt b hb) hb⟩

/-- Before the first three-step path can arrive, only the target row
and its immediate neighbors can feed the target. The second update only
needs the target row itself. No positivity is required to the left of g. -/
theorem early_pressure (i g : Fin n) (hi : i.val = g.val + 3)
    (hp : ∀ a j, 0 ≤ A a j)
    (hrow : ∀ a : Fin n, a.val ≤ i.val+1 → i.val ≤ a.val+1 → (∑ j, A a j) = 1)
    (hsupp : ∀ a : Fin n, a.val ≤ i.val+1 → i.val ≤ a.val+1 →
      ∀ j : Fin n, 0 < A a j → j.val ≤ a.val+1 ∧ a.val ≤ j.val+1)
    (F : ℕ → Fin n → ℝ)
    (hinit : ∀ j : Fin n, g.val ≤ j.val → j.val ≤ i.val+2 → (q:ℝ) < F 0 j)
    (t : ℕ) (ht : t ≤ 2)
    (hstep : ∀ s, s < t → ∀ a : Fin n,
      a.val+s ≤ i.val+1 → i.val+s ≤ a.val+1 →
      (∑ j, A a j * F s j) ≤ F (s+1) a) :
    (q:ℝ) < F t i := by
  have hcone : ∀ s, s ≤ t → ∀ a : Fin n,
      a.val+s ≤ i.val+2 → i.val+s ≤ a.val+2 → (q:ℝ) < F s a := by
    intro s
    induction s with
    | zero =>
      intro _ a hup hlo
      exact hinit a (by omega) (by omega)
    | succ s ih =>
      intro hs a hu hl
      have ha : a.val ≤ i.val+1 := by omega
      have hb : i.val ≤ a.val+1 := by omega
      refine lt_of_lt_of_le (strict_average a (hp a) (hrow a ha hb) ?_)
        (hstep s hs a (by omega) (by omega))
      intro j hj
      obtain ⟨hj₁,hj₂⟩ := hsupp a ha hb j hj
      exact ih (by omega) j (by omega) (by omega)
  exact hcone t le_rfl i (by omega) (by omega)

#print axioms path_bounds
#print axioms early_pressure

end HK.Wire.Plan
