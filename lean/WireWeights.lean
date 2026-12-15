import Challenge
import Operator
import Contact
import Geometry

/-! Weights for the pressure evolution on the current listening graph.
Each gap belongs to at most one active two-gap contact. Equal masses at
the ends of each such contact ensure equality of the two row sums. -/

noncomputable section
namespace HK.Wire

variable {n : ℕ} {w : Fin (n+1) → ℕ} {x : Fin (n+1) → ℝ}

def wireWeight (w : Fin (n+1) → ℕ) (x : Fin (n+1) → ℝ) (a : Fin n) : ℝ :=
  (∑ b, stiffness w 1 x a b)⁻¹

theorem skipWeight_separated (hx : UnitGeometry x) (a b : Fin n)
    (hab : b.val = a.val+1) (ha : skipWeight w 1 x a ≠ 0) :
    skipWeight w 1 x b = 0 := by
  by_cases hb : b.val+1 < n
  · let j : Fin (n+1) := ⟨b.val+2, Nat.succ_lt_succ hb⟩
    have he : b.succ.val = a.val+2 := by rw [Fin.val_succ, hab]
    rw [skipWeight_eq w 1 x a b.succ he] at ha
    have hi : b.succ ∈ heard 1 x a.castSucc := by
      by_contra h
      exact ha (if_neg h)
    have hshort : x b.succ - x a.castSucc ≤ 1 :=
      (le_abs_self _).trans (Finset.mem_filter.mp hi).2
    have hj : j.val = a.castSucc.val+3 := by
      change b.val+2 = a.val+3
      omega
    have hlong := hx.separated a.castSucc b.castSucc b.succ j hab he hj hshort
    rw [skipWeight_eq w 1 x b j rfl]
    apply if_neg
    intro h
    exact hlong.not_le ((le_abs_self _).trans (Finset.mem_filter.mp h).2)
  · exact dif_neg hb

#print axioms skipWeight_separated

theorem stiffness_row_sum (w : Fin (n+1) → ℕ) (hx : UnitGeometry x) (a : Fin n) :
    (∑ b, stiffness w 1 x a b) = (w a.castSucc:ℝ) * w a.succ +
      2 * ∑ b ∈ Finset.univ.erase a, stiffness w 1 x a b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← stiffness_margin w hx.near hx.far a]
  ring

theorem stiffness_row_lower (w : Fin (n+1) → ℕ) (hx : UnitGeometry x) (a : Fin n) :
    (w a.castSucc:ℝ) * w a.succ ≤ ∑ b, stiffness w 1 x a b := by
  rw [stiffness_row_sum w hx]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun b _ => stiffness_nonneg w 1 x a b))

theorem stiffness_row_pos (hw : ∀ i, 0 < w i) (hx : UnitGeometry x) (a : Fin n) :
    0 < ∑ b, stiffness w 1 x a b :=
  (mul_pos (Nat.cast_pos.mpr (hw _)) (Nat.cast_pos.mpr (hw _))).trans_le
    (stiffness_row_lower w hx a)

theorem wireWeight_pos (hw : ∀ i, 0 < w i) (hx : UnitGeometry x) (a : Fin n) :
    0 < wireWeight w x a := inv_pos.mpr (stiffness_row_pos hw hx a)

#print axioms stiffness_row_sum
#print axioms stiffness_row_lower
#print axioms stiffness_row_pos
#print axioms wireWeight_pos

/-- An off-diagonal entry in a row rules out any other off-diagonal entry. -/
theorem stiffness_unique (hx : UnitGeometry x) (a b : Fin n)
    (hab : a ≠ b) (hn : stiffness w 1 x a b ≠ 0)
    (j : Fin n) (hja : j ≠ a) (hjb : j ≠ b) : stiffness w 1 x a j = 0 := by
  by_contra hj
  have hb' := mt (stiffness_far_zero w hx.near hx.far a b) hn
  have hj' := mt (stiffness_far_zero w hx.near hx.far a j) hj
  rcases lt_or_gt_of_ne hab with h | h
  · rw [stiffness_next w hx.near hx.far a b (by omega)] at hn
    rw [stiffness_symm w 1 x a j, stiffness_next w hx.near hx.far j a (by omega)] at hj
    exact hn (skipWeight_separated hx j a (by omega) hj)
  · rw [stiffness_symm w 1 x a b, stiffness_next w hx.near hx.far b a (by omega)] at hn
    rw [stiffness_next w hx.near hx.far a j (by omega)] at hj
    exact hj (skipWeight_separated hx b a (by omega) hn)

theorem stiffness_active_row (hx : UnitGeometry x) (a b : Fin n)
    (hab : a ≠ b) (hn : stiffness w 1 x a b ≠ 0) :
    (∑ j, stiffness w 1 x a j) =
      (w a.castSucc:ℝ) * w a.succ + 2 * stiffness w 1 x a b := by
  rw [stiffness_row_sum w hx, Finset.sum_eq_single b]
  · intro j hj hjb
    exact stiffness_unique hx a b hab hn j (Finset.mem_erase.mp hj).1 hjb
  · exact fun h => (h (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ _⟩)).elim

theorem stiffness_row_upper (hx : UnitGeometry x) {C : ℝ}
    (hc : 0 ≤ C) (hcap : ∀ t, skipWeight w 1 x t ≤ C) (a : Fin n) :
    (∑ j, stiffness w 1 x a j) ≤ (w a.castSucc:ℝ) * w a.succ + 2*C := by
  by_cases he : ∃ b, a ≠ b ∧ stiffness w 1 x a b ≠ 0
  · obtain ⟨b, hab, hn⟩ := he
    rw [stiffness_active_row hx a b hab hn]
    refine add_le_add le_rfl ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hb := mt (stiffness_far_zero w hx.near hx.far a b) hn
    rcases lt_or_gt_of_ne hab with h | h
    · rw [stiffness_next w hx.near hx.far a b (by omega)]
      exact hcap a
    · rw [stiffness_symm w 1 x a b, stiffness_next w hx.near hx.far b a (by omega)]
      exact hcap b
  · have hz : (∑ b ∈ Finset.univ.erase a, stiffness w 1 x a b) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      exact Classical.byContradiction (fun hne =>
        he ⟨b, Ne.symm (Finset.mem_erase.mp hb).1, hne⟩)
    rw [stiffness_row_sum w hx, hz]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num))

#print axioms stiffness_unique
#print axioms stiffness_active_row
#print axioms stiffness_row_upper

theorem wireWeight_bounds {a : Fin n} {lo hi : ℝ} (hlo : 0 < lo)
    (hl : lo ≤ ∑ b, stiffness w 1 x a b) (hh : (∑ b, stiffness w 1 x a b) ≤ hi) :
    1/hi ≤ wireWeight w x a ∧ wireWeight w x a ≤ 1/lo := by
  unfold wireWeight
  rw [← one_div]
  exact ⟨one_div_le_one_div_of_le (hlo.trans_le hl) hh, one_div_le_one_div_of_le hlo hl⟩

theorem wireWeight_product_bounds (hw : ∀ i, 0 < w i) (hx : UnitGeometry x)
    {C : ℝ} (hc : 0 ≤ C) (hcap : ∀ t, skipWeight w 1 x t ≤ C) (a : Fin n) :
    1/((w a.castSucc:ℝ)*w a.succ + 2*C) ≤ wireWeight w x a ∧
    wireWeight w x a ≤ 1/((w a.castSucc:ℝ)*w a.succ) :=
  wireWeight_bounds (mul_pos (Nat.cast_pos.mpr (hw _)) (Nat.cast_pos.mpr (hw _)))
    (stiffness_row_lower w hx a) (stiffness_row_upper hx hc hcap a)

#print axioms wireWeight_bounds
#print axioms wireWeight_product_bounds

variable (hequal : ∀ a b : Fin n, b.val = a.val+1 → skipWeight w 1 x a ≠ 0 →
  w a.castSucc = w b.succ)

include hequal

private theorem wireWeight_next (hx : UnitGeometry x) (a b : Fin n)
    (hab : b.val = a.val+1) (hn : stiffness w 1 x a b ≠ 0) :
    wireWeight w x a = wireWeight w x b := by
  have hm : a.succ = b.castSucc := Fin.ext hab.symm
  have he := hequal a b hab (by rwa [← stiffness_next w hx.near hx.far a b hab])
  have hn' : stiffness w 1 x b a ≠ 0 := by rwa [stiffness_symm w 1 x b a]
  unfold wireWeight
  rw [stiffness_active_row hx a b (by omega) hn,
    stiffness_active_row hx b a (by omega) hn', stiffness_symm w 1 x b a, hm, he, mul_comm]

theorem wireWeight_support (hx : UnitGeometry x) (a b : Fin n)
    (hn : stiffness w 1 x a b ≠ 0) : wireWeight w x a = wireWeight w x b := by
  have hb := mt (stiffness_far_zero w hx.near hx.far a b) hn
  rcases lt_trichotomy a b with h | h | h
  · exact wireWeight_next hequal hx a b (by omega) hn
  · rw [h]
  · rw [stiffness_symm w 1 x a b] at hn
    exact (wireWeight_next hequal hx b a (by omega) hn).symm

theorem wireWeight_column (hw : ∀ i, 0 < w i) (hx : UnitGeometry x) (b : Fin n) :
    (∑ a, wireWeight w x a * stiffness w 1 x a b) = 1 := by
  have he (a : Fin n) :
      wireWeight w x a * stiffness w 1 x a b = wireWeight w x b * stiffness w 1 x b a := by
    by_cases h : stiffness w 1 x a b = 0
    · rw [stiffness_symm w 1 x b a, h, mul_zero, mul_zero]
    · rw [wireWeight_support hequal hx a b h, stiffness_symm w 1 x b a]
  simp_rw [he]
  rw [← Finset.mul_sum, wireWeight, inv_mul_cancel₀ (stiffness_row_pos hw hx b).ne']

theorem wireWeight_invariant (hw : ∀ i, 0 < w i) (hx : UnitGeometry x)
    (v : Fin (n+1) → ℝ) (h₀ : v 0 = 0) (hₙ : v (Fin.last n) = 0) (b : Fin n) :
    (∑ a, wireWeight w x a * operator (stiffness w 1 x) v a b) = wireWeight w x b :=
  operator_invariant v (wireWeight w x) h₀ hₙ (wireWeight_column hequal hw hx) b

#print axioms wireWeight_support
#print axioms wireWeight_column
#print axioms wireWeight_invariant

end HK.Wire
end
