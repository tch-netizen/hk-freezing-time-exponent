import Challenge
import Operator

/-! A harmonic coordinate on the interior gaps of a chain. The reciprocal
condition on the site mobilities is only needed away from the endpoints. -/

namespace HK.Wire

variable {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {v L : Fin (n+1) → ℝ}

private theorem coord_cast (i : Fin n) : i.castSucc.val = i.val := rfl

/-- The signed sum of the site lengths between a target gap and another gap. -/
noncomputable def coordinate (L : Fin (n+1) → ℝ) (target a : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin (n+1) => j.val ≤ a.val), L j) -
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n+1) => j.val ≤ target.val), L j

theorem coordinate_zero (L : Fin (n+1) → ℝ) (target : Fin n) :
    coordinate L target target = 0 := sub_self _

theorem coordinate_step (L : Fin (n+1) → ℝ) (target a b : Fin n)
    (hab : b.val = a.val+1) :
    coordinate L target b - coordinate L target a = L b.castSucc := by
  let s := Finset.univ.filter (fun j : Fin (n+1) => j.val ≤ b.val)
  have hb : b.castSucc ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have he : s.erase b.castSucc =
      Finset.univ.filter (fun j : Fin (n+1) => j.val ≤ a.val) := by
    ext j
    simp only [s, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_eq, Fin.ext_iff, coord_cast]
    omega
  have hs := Finset.sum_erase_add s L hb
  rw [he] at hs
  unfold coordinate
  dsimp only [s] at hs
  linarith only [hs]

theorem coordinate_divergence (L : Fin (n+1) → ℝ) (target : Fin n)
    (j : Fin (n+1)) (hl : j.val ≠ 0) (hr : j.val < n) :
    divergence (coordinate L target) j = L j := by
  let a : Fin n := ⟨j.val-1, by omega⟩
  let b : Fin n := ⟨j.val, hr⟩
  have hab : b.val = a.val+1 := (Nat.sub_add_cancel (by omega : 1 ≤ j.val)).symm
  have ha : a.succ = j := Fin.ext hab.symm
  have hb : b.castSucc = j := Fin.ext rfl
  have he := divergence_inside (coordinate L target) a b (ha.trans hb.symm)
  rwa [ha, coordinate_step L target a b hab, hb] at he

#print axioms coordinate_zero
#print axioms coordinate_step
#print axioms coordinate_divergence

private theorem interior_support
    (hK : ∀ a b : Fin n, a.val+1 < b.val ∨ b.val+1 < a.val → K a b = 0)
    {a b : Fin n} (hl : 2 ≤ a.val) (hr : a.val+2 < n) (hk : K a b ≠ 0) :
    b.castSucc.val ≠ 0 ∧ b.castSucc.val < n ∧ b.succ.val ≠ 0 ∧ b.succ.val < n := by
  have hn := mt (hK a b) hk
  simp only [coord_cast, Fin.val_succ]
  omega

theorem coordinate_harmonic
    (hK : ∀ a b : Fin n, a.val+1 < b.val ∨ b.val+1 < a.val → K a b = 0)
    (hv : ∀ j : Fin (n+1), j.val ≠ 0 → j.val < n → v j * L j = 1)
    (target a : Fin n) (hl : 2 ≤ a.val) (hr : a.val+2 < n) :
    (∑ b, operator K v a b * coordinate L target b) = coordinate L target a := by
  apply operator_harmonic
  intro b hk
  obtain ⟨h₁, h₂, h₃, h₄⟩ := interior_support hK hl hr hk
  rw [coordinate_divergence L target _ h₁ h₂, coordinate_divergence L target _ h₃ h₄,
    hv _ h₁ h₂, hv _ h₃ h₄]

theorem operator_interior_sum
    (hK : ∀ a b : Fin n, a.val+1 < b.val ∨ b.val+1 < a.val → K a b = 0)
    (v : Fin (n+1) → ℝ) (a : Fin n) (hl : 2 ≤ a.val) (hr : a.val+2 < n) :
    (∑ b, operator K v a b) = 1 := by
  have he := operator_harmonic K v (fun _ => 1) a (by
    intro b hk
    obtain ⟨h₁, h₂, h₃, h₄⟩ := interior_support hK hl hr hk
    rw [divergence_const _ h₁ h₂, divergence_const _ h₃ h₄, mul_zero, mul_zero])
  simpa only [mul_one] using he

#print axioms coordinate_harmonic
#print axioms operator_interior_sum

theorem laplace_far (v : Fin (n+1) → ℝ) (a b : Fin n)
    (h : a.val+1 < b.val ∨ b.val+1 < a.val) : laplace v a b = 0 := by
  rw [laplace, Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro j _
  simp only [incidence, Fin.ext_iff, coord_cast, Fin.val_succ]
  split_ifs <;> first | simp only [sub_self, mul_zero, zero_mul] | omega

theorem operator_support
    (hK : ∀ a b : Fin n, a.val+1 < b.val ∨ b.val+1 < a.val → K a b = 0)
    (a b : Fin n) (hne : operator K v a b ≠ 0) :
    a.val ≤ b.val+2 ∧ b.val ≤ a.val+2 := by
  by_contra hf
  apply hne
  rw [operator, Matrix.sub_apply, Matrix.one_apply, if_neg (show a ≠ b by omega),
    Matrix.mul_apply]
  have hz : (∑ j, K a j * laplace v j b) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : a.val+1 < j.val ∨ j.val+1 < a.val
    · rw [hK a j h, zero_mul]
    · rw [laplace_far v j b (by omega), mul_zero]
  rw [hz, sub_zero]

#print axioms laplace_far
#print axioms operator_support

private theorem coordinate_close {D : ℝ} (hlo : ∀ j, 1 ≤ L j) (hd : 0 ≤ D)
    (target a b : Fin n) (h₁ : a.val ≤ b.val) (h₂ : b.val ≤ a.val+2)
    (hhi : ∀ j : Fin (n+1), a.val < j.val → j.val ≤ b.val → L j ≤ D) :
    |coordinate L target b - coordinate L target a| ≤ 2*D := by
  rcases h₁.eq_or_lt with h | h
  · rw [Fin.ext h, sub_self, abs_zero]
    positivity
  have hu := hhi b.castSucc h le_rfl
  have hl := hlo b.castSucc
  by_cases he : b.val = a.val+1
  · rw [coordinate_step L target a b he]
    exact abs_le.mpr ⟨by linarith only [hl, hd], by linarith only [hu, hd]⟩
  let c : Fin n := ⟨a.val+1, by omega⟩
  have hc : c.val = a.val+1 := rfl
  have hm := hhi c.castSucc (Nat.lt_succ_self _) (show a.val+1 ≤ b.val from h)
  have hs := coordinate_step L target a c hc
  have ht := coordinate_step L target c b (by omega)
  exact abs_le.mpr ⟨by linarith only [hs, ht, hl, hlo c.castSucc, hd],
    by linarith only [hs, ht, hu, hm]⟩

theorem coordinate_jump {D : ℝ}
    (hK : ∀ a b : Fin n, a.val+1 < b.val ∨ b.val+1 < a.val → K a b = 0)
    (hlo : ∀ j, 1 ≤ L j) (target a : Fin n)
    (hhi : ∀ j : Fin (n+1), a.val ≤ j.val+2 → j.val ≤ a.val+2 → L j ≤ D)
    (b : Fin n) (hne : operator K v a b ≠ 0) :
    |coordinate L target a - coordinate L target b| ≤ 2*D := by
  obtain ⟨hal, hbl⟩ := operator_support hK a b hne
  have hd : 0 ≤ D := zero_le_one.trans ((hlo a.castSucc).trans
    (hhi a.castSucc (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  rcases le_total b.val a.val with he | he
  · exact coordinate_close hlo hd target b a he hal (fun j hj hk => hhi j (by omega) (by omega))
  · rw [abs_sub_comm]
    exact coordinate_close hlo hd target a b he hbl (fun j hj hk => hhi j (by omega) (by omega))

#print axioms coordinate_jump

private theorem coordinate_dominates (hlo : ∀ j, 1 ≤ L j) (target : Fin n) :
    Monotone (fun a => coordinate L target a - (a.val:ℝ)) := by
  cases n with
  | zero => exact Fin.elim0 target
  | succ n =>
    intro i j
    induction j using Fin.induction with
    | zero =>
      intro h
      have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
      rw [hi]
    | succ j ih =>
      intro h
      rcases h.eq_or_lt with he | he
      · rw [he]
      refine (ih (Nat.le_of_lt_succ he)).trans ?_
      have hj := coordinate_step L target j.castSucc j.succ rfl
      simp only [coord_cast, Fin.val_succ, Nat.cast_succ]
      linarith only [hj, hlo j.succ.castSucc]

theorem coordinate_distance (hlo : ∀ j, 1 ≤ L j) (target a : Fin n) :
    |(a.val:ℝ) - (target.val:ℝ)| ≤ |coordinate L target a| := by
  have hz := coordinate_zero L target
  have hm := coordinate_dominates hlo target
  rcases le_total a target with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    have he := hm h
    dsimp only at he
    linarith only [he, hz, neg_le_abs (coordinate L target a)]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    have he := hm h
    dsimp only at he
    linarith only [he, hz, le_abs_self (coordinate L target a)]

/-- A gap outside the integer window gives a nonpositive tent value. -/
theorem coordinate_outside (hlo : ∀ j, 1 ≤ L j) (target a : Fin n) (r : ℕ)
    (h : a.val+r ≤ target.val ∨ target.val+r ≤ a.val) :
    (r:ℝ)^2 ≤ coordinate L target a ^ 2 := by
  have hr : (r:ℝ) ≤ |(a.val:ℝ) - target.val| := by
    rcases h with h | h
    · have he : (a.val:ℝ) + r ≤ target.val := by exact_mod_cast h
      linarith only [he, neg_le_abs ((a.val:ℝ) - target.val)]
    · have he : (target.val:ℝ) + r ≤ a.val := by exact_mod_cast h
      linarith only [he, le_abs_self ((a.val:ℝ) - target.val)]
  rw [← sq_abs (coordinate L target a)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hr.trans (coordinate_distance hlo target a)) 2

#print axioms coordinate_distance
#print axioms coordinate_outside

end HK.Wire
