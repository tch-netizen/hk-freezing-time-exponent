import Challenge
import PulseKernel

namespace HK.Wire

variable {n : ℕ} {P Q K : Matrix (Fin n) (Fin n) ℝ} {C c ρ σ : ℝ}

theorem power_entry_nonneg (hp : ∀ i j, 0 ≤ P i j) (s : ℕ) (i j : Fin n) :
    0 ≤ (P^s) i j := by
  induction s generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ s ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp i k) (ih k)

/-- A one-step loss of at most C in the test function costs at most sC
after s rounds. The row sums only have to be bounded above by one. -/
theorem tent_iterate (hp : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, (∑ j, P i j) ≤ 1)
    (b : Fin n → ℝ) (hC : 0 ≤ C)
    (hstep : ∀ j, b j - C ≤ ∑ k, P j k * b k) (s : ℕ) (i : Fin n) :
    b i - (s : ℝ) * C ≤ ∑ j, (P^s) i j * b j := by
  induction s generalizing i with
  | zero => simp [Matrix.one_apply, ite_mul]
  | succ s ih =>
    have hcost := mul_le_mul_of_nonneg_right (hrow i)
      (show 0 ≤ (s : ℝ) * C by positivity)
    calc
      _ ≤ ∑ k, P i k * (b k - (s : ℝ) * C) := by
        simp only [Nat.cast_succ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        linarith only [hstep i, hcost]
      _ ≤ ∑ k, P i k * (∑ j, (P^s) k j * b j) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih k) (hp i k)
      _ = _ := by
        rw [pow_succ']
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm

/-- At the top of the tent, half the initial mass survives while 2sC ≤ 1. -/
theorem survival (hp : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, (∑ j, P i j) ≤ 1)
    (b : Fin n → ℝ) (hb : ∀ j, b j ≤ 1) (hC : 0 ≤ C)
    (hstep : ∀ j, b j - C ≤ ∑ k, P j k * b k)
    (s : ℕ) (i : Fin n) (hi : b i = 1) (ht : 2 * (s : ℝ) * C ≤ 1) :
    1 / 2 ≤ ∑ j, (P^s) i j := by
  have h := tent_iterate hp hrow b hC hstep s i
  refine le_trans (by linarith only [hi, ht] : 1 / 2 ≤ b i - (s : ℝ) * C)
    (h.trans ?_)
  exact Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (power_entry_nonneg hp s i j) (hb j)

/-- A lower bound on a single entry of a second nonnegative matrix
converts a return estimate into a transition estimate. -/
theorem extend_return (hp : ∀ j k, 0 ≤ P j k) (hq : ∀ j k, 0 ≤ Q j k)
    (i f : Fin n) (hρ : ρ ≤ Q i f) :
    P i i * ρ ≤ (P * Q) i f := by
  rw [Matrix.mul_apply]
  exact (mul_le_mul_of_nonneg_left hρ (hp i i)).trans
    (Finset.single_le_sum (f := fun j => P i j * Q j f)
      (fun j _ => mul_nonneg (hp i j) (hq j f)) (Finset.mem_univ i))

/-- An even return followed by a path of length l from i to f.
The positive diagonal factor follows from the return bound itself. -/
theorem pulse_transition (hp : ∀ j k, 0 ≤ P j k) (hrow : ∀ j, (∑ k, P j k) ≤ 1)
    (b : Fin n → ℝ) (hb : ∀ j, b j ≤ 1) (hC : 0 ≤ C)
    (htent : ∀ j, b j - C ≤ ∑ k, P j k * b k)
    (hc : 0 < c) (h : P * K = K * P.transpose)
    (hquad : ∀ x : Fin n → ℝ, c * (∑ j, x j ^ 2) ≤ ∑ j, ∑ k, x j * K j k * x k)
    (s l : ℕ) (i f : Fin n) (hi : b i = 1) (ht : 2 * (s : ℝ) * C ≤ 1)
    (hcol : ∀ j, j ≠ i → K j i = 0) (hρ : 0 < ρ) (hpath : ρ ≤ (P^l) i f) :
    0 < 4 * (n : ℝ) * K i i ∧
      c * ρ ≤ (4 * (n : ℝ) * K i i) * (P^(2*s+l)) i f := by
  have hmass := survival hp hrow b hb hC htent s i hi ht
  have hr := pulse_kernel hc.le h hquad s i hcol hmass
  rw [mul_comm ((P^(2*s)) i i), ← mul_assoc] at hr
  have hpos : 0 < 4 * (n : ℝ) * K i i := by
    by_contra! hle
    exact (hc.trans_le hr).not_le
      (mul_nonpos_of_nonpos_of_nonneg hle (power_entry_nonneg hp (2*s) i i))
  refine ⟨hpos, ?_⟩
  rw [pow_add]
  refine (mul_le_mul_of_nonneg_right hr hρ.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (extend_return (power_entry_nonneg hp (2*s)) (power_entry_nonneg hp l) i f hpath)
    hpos.le

/-- Propagate one nonnegative source through a finite comparison window.
The recurrence need only hold up to the time being estimated. -/
theorem pulse_iterate (hp : ∀ j k, 0 ≤ P j k) (u : ℕ → Fin n → ℝ) (f : Fin n)
    (hinit : ∀ j, (if j = f then σ else 0) ≤ u 0 j)
    (T : ℕ) (hstep : ∀ t, t < T → ∀ j, (∑ k, P j k * u t k) ≤ u (t+1) j)
    (i : Fin n) : (P^T) i f * σ ≤ u T i := by
  induction T generalizing i with
  | zero => simpa [Matrix.one_apply, ite_mul] using hinit i
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.sum_mul]
    refine le_trans ?_ (hstep t (Nat.lt_succ_self _) i)
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ih (fun a ha => hstep a (Nat.lt_succ_of_lt ha)) j) (hp i j)

/-- A positive source at f yields an explicit positive signal at i at time
2s+l, using an l-step transition and the tent estimate at i. -/
theorem pulse_lower_bound (hp : ∀ j k, 0 ≤ P j k) (hrow : ∀ j, (∑ k, P j k) ≤ 1)
    (b : Fin n → ℝ) (hb : ∀ j, b j ≤ 1) (hC : 0 ≤ C)
    (htent : ∀ j, b j - C ≤ ∑ k, P j k * b k)
    (hc : 0 < c) (h : P * K = K * P.transpose)
    (hquad : ∀ x : Fin n → ℝ, c * (∑ j, x j ^ 2) ≤ ∑ j, ∑ k, x j * K j k * x k)
    (s l : ℕ) (i f : Fin n) (hi : b i = 1) (ht : 2 * (s : ℝ) * C ≤ 1)
    (hcol : ∀ j, j ≠ i → K j i = 0) (hρ : 0 < ρ) (hpath : ρ ≤ (P^l) i f)
    (u : ℕ → Fin n → ℝ) (hσ : 0 < σ)
    (hinit : ∀ j, (if j = f then σ else 0) ≤ u 0 j)
    (hstep : ∀ t, t < 2*s+l → ∀ j, (∑ k, P j k * u t k) ≤ u (t+1) j) :
    0 < c * ρ * σ / (4 * (n : ℝ) * K i i) ∧
      c * ρ * σ / (4 * (n : ℝ) * K i i) ≤ u (2*s+l) i := by
  obtain ⟨hpos, htrans⟩ := pulse_transition hp hrow b hb hC htent hc h hquad
    s l i f hi ht hcol hρ hpath
  refine ⟨div_pos (by positivity) hpos, ?_⟩
  refine le_trans ?_ (pulse_iterate hp u f hinit _ hstep i)
  rw [div_le_iff₀ hpos, mul_comm ((P^(2*s+l)) i f * σ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right htrans hσ.le

#print axioms power_entry_nonneg
#print axioms tent_iterate
#print axioms survival
#print axioms extend_return
#print axioms pulse_transition
#print axioms pulse_iterate
#print axioms pulse_lower_bound

end HK.Wire
