import Challenge
import Plan
import Tail

/-! Explicit mixing estimates at the scales of the symmetric plan.
The selected set may be any subset of at most 4k+2 indices. -/

namespace HK.Wire.Plan

private theorem mixing_scales {Q K L : ℝ} (hQ : 207360000 ≤ Q) (hK : 1 ≤ K)
    (hL : L+1 = 8 + 2*(Q^120*K) + 4*K) :
    400 * (6*K/Q) < L * (1/(3*Q)) ∧
      400^2 * (L+1) * (6*K/Q) ≤ (Q^170*K^2) * (1/(72*Q^3)) := by
  have hq : 0 < Q := by linarith only [hQ]
  have hk : 0 < K := by linarith only [hK]
  have h120 : Q ≤ Q^120 := le_self_pow₀ (by linarith only [hQ])
    (by decide : (120:ℕ) ≠ 0)
  have hlarge := mul_le_mul_of_nonneg_right (hQ.trans h120) hk.le
  have h48 : 207360000 ≤ Q^48 :=
    hQ.trans (le_self_pow₀ (by linarith only [hQ]) (by decide : (48:ℕ) ≠ 0))
  constructor
  · have hl : 7200*K < L := by linarith only [hL, hlarge, hK]
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ hq (by positivity)]
    linarith only [mul_lt_mul_of_pos_right hl hq]
  · have hl : L+1 ≤ 3 * (Q^120*K) := by linarith only [hL, hlarge, hK]
    calc
      _ ≤ 400^2 * (3 * (Q^120*K)) * (6*K/Q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num))
          (by positivity)
      _ = 207360000 * (Q^119 * K^2 / 72) := by field_simp; ring
      _ ≤ Q^48 * (Q^119 * K^2 / 72) :=
        mul_le_mul_of_nonneg_right h48 (by positivity)
      _ = _ := by field_simp; ring

variable {N k : ℕ} {w : Fin (N+1) → ℝ}

private theorem tail_numerics (hk : 0 < k) (hN : N+1 = middle k)
    (hwlo : ∀ i, i ≠ 0 → 1/(3*(q:ℝ)) ≤ w i)
    (hwhi : ∀ i, w i ≤ 1/(q:ℝ)) (S : Finset (Fin (N+1))) (hS : S.card ≤ 4*k+2) :
    (∑ i ∈ S, w i) ≤ 6*(k:ℝ)/(q:ℝ) ∧
    400*(6*(k:ℝ)/(q:ℝ)) < (∑ i ∈ Finset.univ.erase 0, w i) ∧
    400^2*((N:ℝ)+1)*(6*(k:ℝ)/(q:ℝ)) ≤
      ((↑(q^170*k^2) : ℝ) * (1/(72*(q:ℝ)^3))) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by decide : 0 < q)
  have hq' : 207360000 ≤ (q:ℝ) := by
    exact_mod_cast (by decide : 207360000 ≤ q)
  have hN' : (N:ℝ)+1 = 8 + 2*((q:ℝ)^120*k) + 4*k := by
    unfold middle pads padScale at hN
    exact_mod_cast hN
  obtain ⟨hmean,htime⟩ := mixing_scales hq' (show 1 ≤ (k:ℝ) by exact_mod_cast hk) hN'
  constructor
  · have hc : (S.card:ℝ) ≤ 6*(k:ℝ) := by
      exact_mod_cast (show S.card ≤ 6*k by omega)
    calc
      _ ≤ ∑ _i ∈ S, (1/(q:ℝ)) := Finset.sum_le_sum (fun i _ => hwhi i)
      _ = (S.card:ℝ) / (q:ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      _ ≤ _ := div_le_div_of_nonneg_right hc hq.le
  constructor
  · refine lt_of_lt_of_le hmean ?_
    have he : (Finset.univ.erase (0 : Fin (N+1))).card = N := by simp
    calc
      _ = ∑ _i ∈ Finset.univ.erase (0 : Fin (N+1)), 1/(3*(q:ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, he]
      _ ≤ _ := Finset.sum_le_sum fun i hi => hwlo i (Finset.mem_erase.mp hi).1
  · push_cast
    exact htime

/-- For the plan's waiting time, concentration in the central suffix forces
a small total excess. If the exceptional endpoint is outside the suffix
and the excess is nonnegative at the final step, every entry is small. -/
theorem stage_tail {P : Matrix (Fin (N+1)) (Fin (N+1)) ℝ}
    (hk : 0 < k) (hN : N+1 = middle k)
    (hp : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, (∑ j, P i j) = 1)
    (hw : ∀ i, 0 < w i) (hinv : ∀ j, (∑ i, w i * P i j) = w j)
    (hwlo : ∀ i, i ≠ 0 → 1/(3*(q:ℝ)) ≤ w i)
    (hwhi : ∀ i, w i ≤ 1/(q:ℝ))
    (hcol : ∀ i, w 0 * P 0 i ≤ w i * (1/200))
    (S : Finset (Fin (N+1))) (hS : S.card ≤ 4*k+2)
    (next : Fin (N+1) → Fin (N+1))
    (hn : ∀ j, j ≠ 0 → j.val < N → (next j).val = j.val + 1)
    (htrans : ∀ i, i ≠ 0 → i.val < N →
      1/(72*(q:ℝ)^3) ≤ w (next i) * P (next i) i * P i i)
    (t : ℕ) (ht : q^170*k^2 < t)
    (u : ℕ → Fin (N+1) → ℝ) (hu : ∀ i, 0 ≤ u 0 i)
    (hinit : (∑ i, w i * u 0 i) ≤ 2/(q:ℝ))
    (hstep : ∀ s, s < t → ∀ i, u (s+1) i ≤ ∑ j, P i j * u s j)
    (hsupp : ∀ i, i ∉ S → u t i = 0) :
    (∑ i, w i * u t i) ≤ 1/(50*(q:ℝ)) ∧
      (0 ∉ S → (∀ i, 0 ≤ u t i) → ∀ i, u t i ≤ 3/50) := by
  obtain ⟨hμ, hmean, htime⟩ := tail_numerics hk hN hwlo hwhi S hS
  have hqn : 0 < q := by decide
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr hqn
  have hmass : (∑ i, w i * u t i) ≤ 1/(50*(q:ℝ)) := by
    calc
      _ ≤ (1/100) * ∑ i, w i * u 0 i :=
        tail_contraction hp hrow hw hinv hcol S next hn
          (1/(72*(q:ℝ)^3)) (by positivity) htrans
          (q^170*k^2) (by positivity)
          (6*(k:ℝ)/(q:ℝ)) hμ hmean htime t ht u hu hstep hsupp
      _ ≤ (1/100) * (2/(q:ℝ)) :=
        mul_le_mul_of_nonneg_left hinit (by norm_num)
      _ = _ := by ring
  refine ⟨hmass, ?_⟩
  intro hz hpos i
  by_cases hi : i = 0
  · subst i
    rw [hsupp 0 hz]
    norm_num
  have hsingle : w i * u t i ≤ ∑ j, w j * u t j :=
    Finset.single_le_sum (f := fun j => w j * u t j)
      (fun j _ => mul_nonneg (hw j).le (hpos j)) (Finset.mem_univ i)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1/(3*(q:ℝ)))
  calc
    _ ≤ w i * u t i := mul_le_mul_of_nonneg_right (hwlo i hi) (hpos i)
    _ ≤ _ := hsingle.trans hmass
    _ = _ := by ring

#print axioms stage_tail

end HK.Wire.Plan
