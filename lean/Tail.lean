import Challenge
import Mixing

/-! The adjoint transfers a terminal support condition to a pointwise bound
on the initial weights. No reversibility of the pressure matrix is required. -/

namespace HK.Wire

variable {n : ℕ}

/-- The weighted adjoint on labelled coordinates. All uses below assume
strictly positive weights. -/
noncomputable def wireAdjoint (P : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => w j * P j i / w i)

variable {P : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ}

theorem adjoint_weight (hw : ∀ i, 0 < w i) (i j : Fin n) :
    w i * wireAdjoint P w i j = w j * P j i := by
  exact mul_div_cancel₀ _ (hw i).ne'

theorem adjoint_properties (hp : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, (∑ j, P i j) = 1)
    (hw : ∀ i, 0 < w i) (hinv : ∀ j, (∑ i, w i * P i j) = w j) :
    (∀ i j, 0 ≤ wireAdjoint P w i j) ∧
    (∀ i, (∑ j, wireAdjoint P w i j) = 1) ∧
    (∀ j, (∑ i, w i * wireAdjoint P w i j) = w j) := by
  refine ⟨fun i j => div_nonneg (mul_nonneg (hw j).le (hp j i)) (hw i).le,
    ?_, ?_⟩
  · intro i
    apply mul_left_cancel₀ (hw i).ne'
    rw [Finset.mul_sum, mul_one]
    simp only [adjoint_weight hw, hinv]
  · intro j
    simp only [adjoint_weight hw, ← Finset.mul_sum, hrow, mul_one]

/-- An inequality version of adjointness for a pressure excess dominated
by one homogeneous matrix step. -/
private theorem dual_step (hw : ∀ i, 0 < w i) {a b u v : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i = ∑ j, wireAdjoint P w i j * a j)
    (hv : ∀ i, v i ≤ ∑ j, P i j * u j) :
    (∑ i, w i * a i * v i) ≤ ∑ j, w j * b j * u j := by
  calc
    _ ≤ ∑ i, w i * a i * ∑ j, P i j * u j := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hv i) (mul_nonneg (hw i).le (ha i))
    _ = _ := by
      simp only [hb, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc (w j) (wireAdjoint P w j i), adjoint_weight hw]
      ring

private theorem dual_time (hw : ∀ i, 0 < w i)
    (ψ u : ℕ → Fin n → ℝ)
    (hψ : ∀ s i, 0 ≤ ψ s i)
    (hstep : ∀ s i, ψ (s+1) i = ∑ j, wireAdjoint P w i j * ψ s j)
    (t : ℕ) (hu : ∀ s, s < t → ∀ i, u (s+1) i ≤ ∑ j, P i j * u s j)
    (k : ℕ) :
    (∑ i, w i * ψ k i * u t i) ≤ ∑ i, w i * ψ (t+k) i * u 0 i := by
  induction t generalizing k with
  | zero => simp
  | succ t ih =>
    have h := dual_step hw (hψ k) (hstep k) (hu t (Nat.lt_succ_self _))
    rw [show t+1+k = t+(k+1) by omega]
    exact h.trans (ih (fun s hs => hu s (Nat.lt_succ_of_lt hs)) (k+1))

/-- The evolved adjoint indicator. -/
private noncomputable def tailTest (P : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (S : Finset (Fin n)) (t : ℕ) (i : Fin n) : ℝ :=
  ∑ j, ((wireAdjoint P w)^t) i j * (if j ∈ S then (1:ℝ) else 0)

private theorem tailTest_zero (S : Finset (Fin n)) (i : Fin n) :
    tailTest P w S 0 i = if i ∈ S then 1 else 0 := by
  simp [tailTest, Matrix.one_apply, ite_mul]

private theorem tailTest_step (S : Finset (Fin n)) (t : ℕ) (i : Fin n) :
    tailTest P w S (t+1) i = ∑ j, wireAdjoint P w i j * tailTest P w S t j := by
  simp only [tailTest, pow_succ', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

variable {N : ℕ}

/-- If a nonnegative excess evolves below the fixed matrix P through t steps
and ends supported on S, its final weighted mass is at most one hundredth of
its initial mass. The column and transition assumptions are stated on P,
with weights clearing the denominators of the adjoint entries. -/
theorem tail_contraction {P : Matrix (Fin (N+1)) (Fin (N+1)) ℝ} {w : Fin (N+1) → ℝ}
    (hp : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, (∑ j, P i j) = 1)
    (hw : ∀ i, 0 < w i) (hinv : ∀ j, (∑ i, w i * P i j) = w j)
    (hcol : ∀ i, w 0 * P 0 i ≤ w i * (1/200))
    (S : Finset (Fin (N+1)))
    (next : Fin (N+1) → Fin (N+1))
    (hn : ∀ j, j ≠ 0 → j.val < N → (next j).val = j.val + 1)
    (γ : ℝ) (hγ : 0 < γ)
    (htrans : ∀ i, i ≠ 0 → i.val < N → γ ≤ w (next i) * P (next i) i * P i i)
    (T : ℕ) (hT : 0 < T)
    (μ : ℝ) (hμ : (∑ i ∈ S, w i) ≤ μ)
    (hmean : 400 * μ < ∑ i ∈ Finset.univ.erase 0, w i)
    (htime : 400^2 * ((N:ℝ)+1) * μ ≤ (T:ℝ) * γ)
    (t : ℕ) (ht : T+1 ≤ t)
    (u : ℕ → Fin (N+1) → ℝ) (hu : ∀ i, 0 ≤ u 0 i)
    (hstep : ∀ s, s < t → ∀ i, u (s+1) i ≤ ∑ j, P i j * u s j)
    (hsupp : ∀ i, i ∉ S → u t i = 0) :
    (∑ i, w i * u t i) ≤ (1/100) * ∑ i, w i * u 0 i := by
  obtain ⟨hp', hrow', hinv'⟩ := adjoint_properties hp hrow hw hinv
  have hcol' (i : Fin (N+1)) : wireAdjoint P w i 0 ≤ 1/200 := by
    apply le_of_mul_le_mul_left _ (hw i)
    rw [adjoint_weight hw]
    exact hcol i
  have htrans' (i : Fin (N+1)) (hi : i ≠ 0) (hi' : i.val < N) :
      γ ≤ w i * wireAdjoint P w i i * wireAdjoint P w i (next i) := by
    rw [adjoint_weight hw, mul_right_comm, adjoint_weight hw]
    exact htrans i hi hi'
  let ψ := tailTest P w S
  have hinit (i : Fin (N+1)) : ψ 0 i = if i ∈ S then 1 else 0 := tailTest_zero S i
  have htest (s : ℕ) (i : Fin (N+1)) :
      ψ (s+1) i = ∑ j, wireAdjoint P w i j * ψ s j := tailTest_step S s i
  have hψ (s : ℕ) (i : Fin (N+1)) : 0 ≤ ψ s i := by
    induction s generalizing i with
    | zero => rw [hinit]; split <;> norm_num
    | succ s ih =>
      rw [htest]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hp' i j) (ih j)
  have hcap := mixing hp' hrow' (fun i => (hw i).le) hinv' hcol' S hinit htest
    next hn γ hγ htrans' T hT μ hμ hmean htime t ht
  calc
    _ = ∑ i, w i * ψ 0 i * u t i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp [hinit, hi]
      · simp [hsupp i hi]
    _ ≤ ∑ i, w i * ψ (t+0) i * u 0 i := dual_time hw ψ u hψ htest t hstep 0
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Nat.add_zero, ← mul_assoc (1/100:ℝ), mul_comm (1/100:ℝ) (w i)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hcap i) (hw i).le) (hu i)

#print axioms adjoint_weight
#print axioms adjoint_properties
#print axioms tail_contraction

end HK.Wire
