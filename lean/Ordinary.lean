import Challenge
import Stage
import RowFormula

/-! Quantitative coefficients from actual neighbourhood masses. -/
noncomputable section
namespace HK.Wire

variable {n : ℕ} {x : Fin (n+1) → ℝ} {w : Fin (n+1) → ℕ}

theorem mobility_nonneg (w : Fin (n+1) → ℕ) (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    0 ≤ mobility w 1 x i := by
  unfold mobility
  positivity

theorem heard_three_lower (hw : ∀ i, 0 < w i) (hx : UnitGeometry x)
    (a b z : Fin (n+1)) (hab : b.val = a.val+1) (hz : z.val = b.val+1) :
    (w a:ℝ)+w b+w z ≤ ∑ j ∈ heard 1 x b, (w j:ℝ) := by
  have sub : ({a,b,z} : Finset _) ⊆ heard 1 x b := by
    intro j hj
    rw [hx.heard_iff]
    left
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> omega
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (w j:ℝ)) sub
    (fun j _ _ => (Nat.cast_pos.mpr (hw j)).le)
  simpa [show a ≠ b by omega, show a ≠ z by omega, show b ≠ z by omega, add_assoc] using hs

theorem ordinary_rates (hw : ∀ i, 0 < w i) (hx : UnitGeometry x) (i : Fin n)
    (hi : 1 ≤ i.val) (hi' : i.val+1 < n) :
    let a := (w i.castSucc:ℝ)
    let b := (w i.succ:ℝ)
    a*b*mobility w 1 x i.castSucc ≤ b/(a+b+1) ∧
      a*b*mobility w 1 x i.succ ≤ a/(a+b+1) := by
  intro a b
  let l : Fin (n+1) := ⟨i.val-1, by omega⟩
  let r : Fin (n+1) := ⟨i.val+2, by omega⟩
  have hl := heard_three_lower hw hx l i.castSucc i.succ (by simp [l]; omega) rfl
  have hr := heard_three_lower hw hx i.castSucc i.succ r rfl rfl
  have ha : 0 < a := Nat.cast_pos.mpr (hw _)
  have hb : 0 < b := Nat.cast_pos.mpr (hw _)
  have h1 (j : Fin (n+1)) : 1 ≤ (w j:ℝ) := by exact_mod_cast (hw j : 1 ≤ w j)
  have hL : a+b+1 ≤ ∑ j ∈ heard 1 x i.castSucc, (w j:ℝ) := by
    dsimp [a,b]
    linarith only [hl,h1 l]
  have hR : a+b+1 ≤ ∑ j ∈ heard 1 x i.succ, (w j:ℝ) :=
    le_trans (add_le_add_left (h1 r) _) hr
  constructor
  · have hm := one_div_le_one_div_of_le (by positivity : 0 < a*(a+b+1))
      (mul_le_mul_of_nonneg_left hL ha.le)
    simp only [one_div] at hm
    calc
      _ ≤ a*b*(a*(a+b+1))⁻¹ := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by field_simp; ring
  · have hm := one_div_le_one_div_of_le (by positivity : 0 < b*(a+b+1))
      (mul_le_mul_of_nonneg_left hR hb.le)
    simp only [one_div] at hm
    calc
      _ ≤ a*b*(b*(a+b+1))⁻¹ := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by field_simp; ring

namespace Plan

def Rates (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Prop :=
  (∀ j, 0 ≤ P i j) ∧ 1/(3*(q:ℝ)) ≤ P i i ∧
    ∀ j : Fin n, j.val+1 = i.val → 2 ≤ i.val → 1/(8*(q:ℝ)) ≤ P i j

theorem ordinary_stay {a b L R : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a*b ≤ 5/2*(q:ℝ)) (hL : L ≤ b/(a+b+1)) (hR : R ≤ a/(a+b+1)) :
    1/(3*(q:ℝ)) ≤ 1-L-R := by
  have hp : a+b+1 ≤ 3*(q:ℝ) := by
    have hq : 4 ≤ (q:ℝ) := by norm_num [q]
    nlinarith only [hab, hq, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hpos : 0 < a+b+1 := by linarith
  calc
    _ ≤ 1/(a+b+1) := one_div_le_one_div_of_le hpos hp
    _ = 1-b/(a+b+1)-a/(a+b+1) := by field_simp; ring
    _ ≤ _ := sub_le_sub (sub_le_sub_left hL _) hR

theorem ordinary_left {a M : ℝ} (ha : (q:ℝ) ≤ a)
    (hm : 1 ≤ M) (hm' : M ≤ 8*(q:ℝ)^2) : 1/(8*(q:ℝ)) ≤ a*M⁻¹ := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by decide : 0 < q)
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith only [hm',mul_le_mul_of_nonneg_right ha hq.le]

theorem ordinary_row {K : Matrix (Fin n) (Fin n) ℝ} {v : Fin (n+1) → ℝ}
    {a b : ℝ} (i : Fin n) (hk : ∀ j, K i j = if j=i then a*b else 0)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a*b ≤ 5/2*(q:ℝ))
    (hL : a*b*v i.castSucc ≤ b/(a+b+1)) (hR : a*b*v i.succ ≤ a/(a+b+1))
    (hl : 0 ≤ v i.castSucc) (hr : 0 ≤ v i.succ)
    (hleft : 2 ≤ i.val → 1/(8*(q:ℝ)) ≤ a*b*v i.castSucc) :
    Rates (operator K v) i := by
  have hd := ordinary_stay ha hb hab hL hR
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by decide : 0 < q)
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  refine ⟨?_,?_,?_⟩
  · intro j
    rw [operator_ordinary v i hk j]
    split_ifs <;> first | exact le_trans (by positivity) hd | positivity
  · simpa only [operator_ordinary v i hk i, if_neg (by omega : i.val+1 ≠ i.val),
      if_pos rfl] using hd
  · intro j hj h
    rw [operator_ordinary v i hk j, if_pos hj]
    exact hleft h

#print axioms ordinary_stay
#print axioms ordinary_left
#print axioms ordinary_row

end Plan

#print axioms mobility_nonneg
#print axioms heard_three_lower
#print axioms ordinary_rates

end HK.Wire
end
