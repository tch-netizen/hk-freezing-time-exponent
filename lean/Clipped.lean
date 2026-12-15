import Challenge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HK.Wire

variable {n : ℕ}

/-- An increasing nonpositive vector is a sum of nonpositive multiples
of prefix indicators. The coefficients vanish wherever the vector does. -/
private theorem negative_prefixes (v : Fin n → ℝ) (hv : Monotone v)
    (hn : ∀ i, v i ≤ 0) :
    ∃ d : Fin n → ℝ, (∀ i, d i ≤ 0) ∧ (∀ i, v i = 0 → d i = 0) ∧
      ∀ j : Fin n, v j = ∑ k : Fin n, if j ≤ k then d k else 0 := by
  let f : ℕ → ℝ := fun i => if h : i < n then -v ⟨i,h⟩ else 0
  let d := fun i : Fin n => f (i.val+1) - f i.val
  have hd : ∀ i : Fin n, d i ≤ 0 := by
    intro i
    dsimp only [d, f]
    rw [dif_pos i.isLt]
    split
    · exact sub_nonpos.mpr (neg_le_neg (hv (by exact Nat.le_succ i.val)))
    · exact sub_nonpos.mpr (neg_nonneg.mpr (hn i))
  refine ⟨d, hd, ?_, ?_⟩
  · intro i hi
    refine le_antisymm (hd i) ?_
    dsimp only [d, f]
    rw [dif_pos i.isLt]
    apply sub_nonneg.mpr
    change -v i ≤ _
    rw [hi, neg_zero]
    split
    · exact neg_nonneg.mpr (hn _)
    · exact le_rfl
  · intro j
    rw [← Finset.sum_filter]
    have ht : v j = ∑ i ∈ Finset.Ico j.val n, (f (i+1) - f i) := by
      rw [Finset.sum_Ico_sub f j.isLt.le]
      simp [f, j.isLt]
    rw [ht]
    symm
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
    · intro i _ k _ he
      exact Fin.ext he
    · intro k hk
      obtain ⟨hle,hlt⟩ := Finset.mem_Ico.mp hk
      exact ⟨⟨k,hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩
    · intro i _
      rfl

private theorem weighted_prefixes (A v d : Fin n → ℝ)
    (hv : ∀ j, v j = ∑ k : Fin n, if j ≤ k then d k else 0) :
    (∑ j, A j * v j) =
      ∑ k, (∑ j ∈ Finset.univ.filter (fun j => j ≤ k), A j) * d k := by
  simp only [hv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : j ≤ k <;> simp [h]

/-- A sufficient one-step order criterion for two rows of a pressure update.
At each cutoff with positive cumulative weight in the second row, the first
row must dominate a common multiple of the second on all earlier prefixes
and be bounded by that multiple on each later entry. -/
theorem clipped_order (A B u : Fin n → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hrows : ∀ h : Fin n, 0 < (∑ j ∈ Finset.univ.filter (fun j => j ≤ h), B j) →
      ∃ L : ℝ, 1 ≤ L ∧
      (∀ k : Fin n, k ≤ h →
        L * (∑ j ∈ Finset.univ.filter (fun j => j ≤ k), B j) ≤
          ∑ j ∈ Finset.univ.filter (fun j => j ≤ k), A j) ∧
      (∀ j : Fin n, h < j → A j ≤ L * B j))
    (hu : Monotone (fun j => min (u j) 0)) :
    min (∑ i, A i * u i) 0 ≤ min (∑ i, B i * u i) 0 := by
  by_cases hb : 0 ≤ ∑ i, B i * u i
  · rw [min_eq_right hb]
    exact min_le_right _ _
  let v := fun i => min (u i) 0
  let s := Finset.univ.filter (fun j => u j < 0)
  have hne : s.Nonempty := by
    by_contra hn
    apply hb
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hB i) ?_
    exact le_of_not_gt (fun h => hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
  let h := s.max' hne
  have hneg : u h < 0 := (Finset.mem_filter.mp (s.max'_mem hne)).2
  have hfront : ∀ j : Fin n, j ≤ h → v j = u j := by
    intro j hj
    have hj' : min (u j) 0 < 0 :=
      (hu hj).trans_lt ((min_le_left (u h) 0).trans_lt hneg)
    apply min_eq_left
    exact le_of_not_gt fun hbad => hj'.ne (min_eq_right hbad.le)
  have htail : ∀ j : Fin n, h < j → v j = 0 := by
    intro j hj
    apply min_eq_right
    exact le_of_not_gt fun hbad =>
      hj.not_le (s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩))
  have hpos : 0 < ∑ j ∈ Finset.univ.filter (fun j => j ≤ h), B j := by
    by_contra! hlo
    apply hb
    refine Finset.sum_nonneg fun j _ => ?_
    rcases le_or_gt j h with hj | hj
    · have hzero : B j = 0 := le_antisymm
        ((Finset.single_le_sum (f := B) (fun i _ => hB i)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).trans hlo) (hB j)
      rw [hzero, zero_mul]
    · exact mul_nonneg (hB j) ((htail j hj).symm.le.trans (min_le_left _ _))
  obtain ⟨L, hL, hpre, hpost⟩ := hrows h hpos
  obtain ⟨d, hd, hz, he⟩ := negative_prefixes v hu (fun i => min_le_right _ _)
  have hv : (∑ i, A i * v i) ≤ L * (∑ i, B i * v i) := by
    rw [weighted_prefixes A v d he, weighted_prefixes B v d he, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases le_or_gt k h with hkh | hkh
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonpos_right (hpre k hkh) (hd k)
    · rw [hz k (htail k hkh), mul_zero, mul_zero, mul_zero]
  have hw : (∑ i, A i * (u i - v i)) ≤ L * (∑ i, B i * (u i - v i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases le_or_gt j h with hjh | hjh
    · simp [hfront j hjh]
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpost j hjh)
        (sub_nonneg.mpr (min_le_left _ _))
  have hbound : (∑ i, A i * u i) ≤ L * ∑ i, B i * u i := by
    simp only [mul_sub, Finset.sum_sub_distrib] at hw
    linarith only [hv, hw]
  rw [min_eq_left (lt_of_not_ge hb).le]
  refine (min_le_left _ _).trans (hbound.trans ?_)
  simpa using mul_le_mul_of_nonpos_right hL (lt_of_not_ge hb).le

#print axioms clipped_order

private theorem prefix_previous (j i : Fin n) (hi : i.val+1 = j.val)
    (A : Fin n → ℝ) :
    (∑ k ∈ Finset.univ.filter (fun k => k ≤ i), A k) =
      (∑ k ∈ Finset.univ.filter (fun k => k ≤ j), A k) - A j := by
  have he : Finset.univ.filter (fun k => k ≤ i) =
      (Finset.univ.filter (fun k => k ≤ j)).erase j := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    omega
  rw [he, eq_sub_iff_add_eq]
  exact Finset.sum_erase_add _ A (by simp)

/-- For probability rows the cross-product inequalities on cumulative
weights supply the multiplier in clipped_order. They allow zero prefixes. -/
theorem clipped_rows_of_cross (A B : Fin n → ℝ)
    (_hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hsA : ∑ i, A i = 1) (hsB : ∑ i, B i = 1)
    (hcross : ∀ k h : Fin n, k ≤ h →
      (∑ j ∈ Finset.univ.filter (fun j => j ≤ h), A j) *
        (∑ j ∈ Finset.univ.filter (fun j => j ≤ k), B j) ≤
      (∑ j ∈ Finset.univ.filter (fun j => j ≤ k), A j) *
        (∑ j ∈ Finset.univ.filter (fun j => j ≤ h), B j)) :
    ∀ h : Fin n, 0 < (∑ j ∈ Finset.univ.filter (fun j => j ≤ h), B j) →
      ∃ L : ℝ, 1 ≤ L ∧
      (∀ k : Fin n, k ≤ h →
        L * (∑ j ∈ Finset.univ.filter (fun j => j ≤ k), B j) ≤
          ∑ j ∈ Finset.univ.filter (fun j => j ≤ k), A j) ∧
      (∀ j : Fin n, h < j → A j ≤ L * B j) := by
  intro h hp
  let a := fun t : Fin n => ∑ j ∈ Finset.univ.filter (fun j => j ≤ t), A j
  let b := fun t : Fin n => ∑ j ∈ Finset.univ.filter (fun j => j ≤ t), B j
  change 0 < b h at hp
  refine ⟨a h / b h, ?_, ?_, ?_⟩
  · let last : Fin n := ⟨n-1, by have := h.isLt; omega⟩
    have hlast : ∀ j : Fin n, j ≤ last := by
      intro j
      change j.val ≤ n-1
      omega
    have he : Finset.univ.filter (fun j => j ≤ last) = Finset.univ := by
      ext j
      simp [hlast j]
    have hc := hcross h last (hlast h)
    rw [he, hsA, hsB, one_mul, mul_one] at hc
    exact (one_le_div hp).mpr hc
  · intro k hk
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    exact hcross k h hk
  · intro j hj
    let i : Fin n := ⟨j.val-1, by omega⟩
    have hi : i.val+1 = j.val := by
      change j.val-1+1 = j.val
      omega
    have hbj : 0 < b j := hp.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.monotone_filter_right _ (fun k hkh => hkh.trans hj.le))
      (fun k _ _ => hB k))
    have hc := hcross i j (by omega)
    rw [prefix_previous j i hi B, prefix_previous j i hi A] at hc
    have hjrow : A j ≤ a j / b j * B j := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hbj]
      dsimp only [a, b]
      linarith only [hc]
    have hratio : a j / b j ≤ a h / b h :=
      (div_le_div_iff₀ hbj hp).mpr (hcross h j hj.le)
    exact hjrow.trans (mul_le_mul_of_nonneg_right hratio (hB j))

#print axioms clipped_rows_of_cross

end HK.Wire
