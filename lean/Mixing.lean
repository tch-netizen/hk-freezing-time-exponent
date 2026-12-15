import Challenge
import Jensen
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

/-! Finite-time contraction for the adjoint pressure evolution.
The exceptional index 0 only needs a small incoming column. On the remaining
indices a weighted Jensen budget controls the sum of squared differences. -/

namespace HK.Wire

variable {N : ℕ}

private theorem segment_sum (x : Fin (N+1) → ℝ) (next : Fin (N+1) → Fin (N+1))
    (hn : ∀ j, j ≠ 0 → j.val < N → (next j).val = j.val + 1)
    (a b : Fin (N+1)) (ha : a ≠ 0) (hab : a ≤ b) :
    |x b - x a| ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N+1) => j ≠ 0 ∧ j.val < N),
        |x j - x (next j)| := by
  let I := Finset.univ.filter (fun j : Fin (N+1) => a ≤ j ∧ j < b)
  have hsub : I ⊆ Finset.univ.filter
      (fun j : Fin (N+1) => j ≠ 0 ∧ j.val < N) := by
    intro j hj
    obtain ⟨ha',hb'⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun he => ha ((ha'.trans_eq he).antisymm (Fin.zero_le a)), by omega⟩
  let f (k : ℕ) := if hk : k < N+1 then x ⟨k,hk⟩ else 0
  have hsum : x b - x a = ∑ j ∈ I, (x (next j) - x j) := by
    have ht : (∑ k ∈ Finset.Ico a.val b.val, (f (k+1) - f k)) = x b - x a := by
      rw [Finset.sum_Ico_sub f (show a.val ≤ b.val from hab)]
      simp [f, a.isLt, b.isLt]
    rw [← ht]
    symm
    refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2
    · intro i _ j _ he
      exact Fin.ext he
    · intro k hk
      obtain ⟨ha',hb'⟩ := Finset.mem_Ico.mp hk
      exact ⟨⟨k,hb'.trans b.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha', hb'⟩, rfl⟩
    · intro j hj
      obtain ⟨hne,hlt⟩ := (Finset.mem_filter.mp (hsub hj)).2
      rw [← hn j hne hlt]
      simp [f, (next j).isLt, j.isLt]
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => abs_nonneg _))
  exact Finset.sum_le_sum (fun j _ => (abs_sub_comm _ _).le)

private theorem oscillation (x : Fin (N+1) → ℝ) (next : Fin (N+1) → Fin (N+1))
    (hn : ∀ j, j ≠ 0 → j.val < N → (next j).val = j.val + 1)
    (a b : Fin (N+1)) (ha : a ≠ 0) (hb : b ≠ 0) :
    (x b - x a)^2 ≤ ((N:ℝ)+1) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N+1) => j ≠ 0 ∧ j.val < N),
        (x j - x (next j))^2 := by
  let s := Finset.univ.filter (fun j : Fin (N+1) => j ≠ 0 ∧ j.val < N)
  have h : |x b - x a| ≤ ∑ j ∈ s, |x j - x (next j)| := by
    rcases le_total a b with hab | hba
    · exact segment_sum x next hn a b ha hab
    · rw [abs_sub_comm]
      exact segment_sum x next hn b a hb hba
  have hc : (s.card : ℝ) ≤ (N:ℝ)+1 := by
    exact_mod_cast (show s.card ≤ N+1 by simpa using Finset.card_le_univ s)
  have hcs : (∑ j ∈ s, |x j - x (next j)|)^2 ≤
      (s.card:ℝ) * ∑ j ∈ s, (x j - x (next j))^2 := by
    simpa only [one_mul, one_pow, sq_abs, Finset.sum_const, nsmul_eq_mul, mul_one]
      using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ))
        (fun j => |x j - x (next j)|)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_right hc
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

variable {P : Matrix (Fin (N+1)) (Fin (N+1)) ℝ} {w : Fin (N+1) → ℝ}
    {x : ℕ → Fin (N+1) → ℝ}

private theorem iterate_cap (hp : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, (∑ j, P i j) = 1)
    (hstep : ∀ t i, x (t+1) i = ∑ j, P i j * x t j)
    {c : ℝ} {s t : ℕ} (hs : ∀ i, x s i ≤ c) (ht : s ≤ t) : ∀ i, x t i ≤ c := by
  induction t, ht using Nat.le_induction with
  | base => exact hs
  | succ t _ ih =>
    intro i
    rw [hstep]
    calc
      _ ≤ ∑ j, P i j * c :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hp i j)
      _ = c := by rw [← Finset.sum_mul, hrow, one_mul]

private theorem exceptional_column (hp : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, (∑ j, P i j) = 1) (hcol : ∀ i, P i 0 ≤ 1/200)
    (hstep : ∀ t i, x (t+1) i = ∑ j, P i j * x t j)
    {s : ℕ} (hzero : x s 0 ≤ 1)
    (hbulk : ∀ i, i ≠ 0 → x s i ≤ 1/200) :
    ∀ i, x (s+1) i ≤ 1/100 := by
  intro i
  rw [hstep]
  calc
    _ ≤ ∑ j, (P i j * (1/200) + if j = 0 then P i 0 else 0) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j = 0
      · subst j
        rw [if_pos rfl]
        exact (mul_le_of_le_one_right (hp i 0) hzero).trans
          (le_add_of_nonneg_left (mul_nonneg (hp i 0) (by norm_num)))
      · rw [if_neg hj, add_zero]
        exact mul_le_mul_of_nonneg_left (hbulk j hj) (hp i j)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hrow]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      linarith only [hcol i]

private theorem mass_and_sign (hp : ∀ i j, 0 ≤ P i j)
    (hinv : ∀ j, (∑ i, w i * P i j) = w j)
    (hstep : ∀ t i, x (t+1) i = ∑ j, P i j * x t j)
    (S : Finset (Fin (N+1))) (hinit : ∀ i, x 0 i = if i ∈ S then 1 else 0)
    (t : ℕ) : (∀ i, 0 ≤ x t i) ∧ (∑ i, w i * x t i) = ∑ i ∈ S, w i := by
  induction t with
  | zero =>
    constructor
    · intro i
      rw [hinit]
      split <;> norm_num
    · simp only [hinit, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      simp
  | succ t ih =>
    constructor
    · intro i
      rw [hstep]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hp i j) (ih.1 j)
    · simp only [hstep, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hinv, ih.2]

/-- Finite contraction of a central suffix, or of any other small set S.
The available T updates give one row profile where all nonzero indices
differ by at most 1/400. A weighted mean bound gives one entry at most
1/400. One further step controls index zero using the small first column.

For the wire apply this to the adjoint averaging matrix. With T one less
than the minimum wait and a tail of at most 4r+2 gaps, take μ=(4r+2)/q.
The two size inequalities follow by making r/m small after fixing the
positive transition bound γ and the waiting time coefficient. -/
theorem mixing (hp : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, (∑ j, P i j) = 1)
    (hw : ∀ i, 0 ≤ w i) (hinv : ∀ j, (∑ i, w i * P i j) = w j)
    (hcol : ∀ i, P i 0 ≤ 1/200)
    (S : Finset (Fin (N+1))) (hinit : ∀ i, x 0 i = if i ∈ S then 1 else 0)
    (hstep : ∀ t i, x (t+1) i = ∑ j, P i j * x t j)
    (next : Fin (N+1) → Fin (N+1))
    (hn : ∀ j, j ≠ 0 → j.val < N → (next j).val = j.val + 1)
    (γ : ℝ) (hγ : 0 < γ)
    (htrans : ∀ i, i ≠ 0 → i.val < N → γ ≤ w i * P i i * P i (next i))
    (T : ℕ) (hT : 0 < T)
    (μ : ℝ) (hμ : (∑ i ∈ S, w i) ≤ μ)
    (hmean : 400 * μ < ∑ i ∈ Finset.univ.erase 0, w i)
    (htime : 400^2 * ((N:ℝ)+1) * μ ≤ (T:ℝ) * γ)
    (t : ℕ) (ht : T+1 ≤ t) : ∀ j, x t j ≤ 1/100 := by
  let seg := Finset.univ.filter (fun i : Fin (N+1) => i ≠ 0 ∧ i.val < N)
  have he : (∑ i, w i * (x 0 i)^2) ≤ μ := by
    have hs (i : Fin (N+1)) : (x 0 i)^2 = x 0 i := by
      rw [hinit]
      split <;> norm_num
    simp only [hs, (mass_and_sign hp hinv hstep S hinit 0).2]
    exact hμ
  obtain ⟨s,hs,hsum⟩ := jensen_small_step hp hrow hw hinv x T hT
    (fun t _ => hstep t) seg next γ (fun i hi =>
      htrans i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2)
  have hmass := mass_and_sign hp hinv hstep S hinit s
  have hmin : ∃ a, a ≠ 0 ∧ x s a ≤ 1/400 := by
    by_contra! h
    have hl : (∑ i ∈ Finset.univ.erase 0, w i) * (1/400) ≤
        ∑ i, w i * x s i := by
      rw [Finset.sum_mul]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset 0 Finset.univ)
        (fun i _ _ => mul_nonneg (hw i) (hmass.1 i)))
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (h i (Finset.mem_erase.mp hi).1).le (hw i)
    linarith only [hl, hmass.2, hμ, hmean]
  obtain ⟨a, ha, hlo⟩ := hmin
  have hbulk (b : Fin (N+1)) (hb : b ≠ 0) : x s b ≤ 1/200 := by
    have hosc := oscillation (x s) next hn a b ha hb
    let G := ∑ i ∈ seg, (x s i - x s (next i))^2
    have hg : (T:ℝ) * γ * G ≤ μ := by
      rw [mul_assoc]
      exact hsum.trans he
    have hsmall : 400^2 * ((N:ℝ)+1) * G ≤ 1 := by
      apply le_of_mul_le_mul_left _ (show 0 < (T:ℝ) * γ by positivity)
      linarith only [htime, mul_le_mul_of_nonneg_left hg
        (by positivity : 0 ≤ 400^2 * ((N:ℝ)+1))]
    change (x s b - x s a)^2 ≤ ((N:ℝ)+1) * G at hosc
    have hdiff : x s b - x s a ≤ 1/400 := by
      by_contra! hbad
      have hh := pow_lt_pow_left₀ hbad (by norm_num : (0:ℝ) ≤ 1/400)
        (by decide : 2 ≠ 0)
      linarith only [hh, hosc, hsmall]
    linarith only [hdiff, hlo]
  have hcap (i : Fin (N+1)) : x 0 i ≤ 1 := by
    rw [hinit]
    split <;> norm_num
  have hz : x s 0 ≤ 1 := iterate_cap hp hrow hstep hcap (Nat.zero_le s) 0
  exact iterate_cap hp hrow hstep (exceptional_column hp hrow hcol hstep hz hbulk)
    (by omega)

#print axioms mixing

end HK.Wire
