import Challenge
import PairInfluence
import PlanReset

/-! At most one recently switched pair can exceed the ordinary cap.
Its total coefficient in any row is at most one half. -/

namespace HK.Wire.Plan

variable {k N r u t : ℕ} {hN : N+1 = middle k} {f g : Fin (N+1)}

def Cap (hN : N+1 = middle k) (u : ℕ) : Prop :=
  (∀ i, leftPressure hN u 0 i ≤ (q:ℝ)+3/5) ∨
    ∃ f g : Fin (N+1), g.val = f.val+1 ∧
      skipWeight (weights k) 1 (state k u) (halfGap (half_length hN) f) ≠ 0 ∧
      (∀ i, leftPressure hN u 0 i ≤ (q:ℝ)+11/10) ∧
      (∀ i, i ≠ f → i ≠ g → leftPressure hN u 0 i ≤ (q:ℝ)+1/10)

theorem SwitchRows.cap (h : SwitchRows hN u t f g)
    (hy : UnitGeometry (state k (u+t)))
    (hspan : leftGap hN (u+t) f + leftGap hN (u+t) g ≤ 1)
    (hhi : ∀ i, leftPressure hN u t i ≤ (q:ℝ)+1/10) : Cap hN (u+t) := by
  let e := halfGap (half_length hN)
  have hfg : (e g).val = (e f).val+1 := h.next
  have hne : e g ≠ e f := by omega
  refine Or.inr ⟨f,g,h.next,?_,?_,?_⟩
  · rw [← stiffness_next (weights k) hy.near hy.far (e f) (e g) hfg]
    rw [h.delta, h.before f (.inl rfl), if_neg hne, if_pos (Or.inl rfl),
      if_neg hne, if_pos rfl]
    norm_num
  · intro i
    rw [h.pressure i]
    split <;> linarith only [hhi i,hspan]
  · intro i hi hj
    rw [h.pressure i, if_neg (not_or.mpr ⟨hi,hj⟩), add_zero]
    exact hhi i

private theorem cap_row {n : ℕ} (A F : Fin n → ℝ) (a b : Fin n)
    (hp : ∀ j, 0 ≤ A j) (hs : (∑ j, A j) = 1)
    (hb : A a + A b ≤ 1/2) (hhi : ∀ j, F j ≤ (q:ℝ)+11/10)
    (hrest : ∀ j, j ≠ a → j ≠ b → F j ≤ (q:ℝ)+1/10) :
    (∑ j, A j * F j) ≤ (q:ℝ)+3/5 := by
  have hpt (j : Fin n) : F j ≤
      (q:ℝ)+1/10 + (if j = a then 1 else 0) + (if j = b then 1 else 0) := by
    by_cases ha : j = a
    · rw [if_pos ha]
      split <;> linarith only [hhi j]
    rw [if_neg ha]
    by_cases hbj : j = b
    · rw [if_pos hbj]
      linarith only [hhi j]
    rw [if_neg hbj, add_zero, add_zero]
    exact hrest j ha hbj
  calc
    _ ≤ ∑ j, A j * ((q:ℝ)+1/10 + (if j = a then 1 else 0) +
          (if j = b then 1 else 0)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpt j) (hp j)
    _ = (q:ℝ)+1/10 + A a + A b := by
      simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul, hs, one_mul]
    _ ≤ _ := by linarith only [hb]

/-- The current geometry already gives nonnegative pressure at the first
cut. Hence the endpoint load can be discarded for the upper estimate. -/
theorem leftPressure_upper_step (hk : 0 < k) (hr : r ≤ k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u))
    (hN : N+1 = middle k) (i : Fin (N+1)) :
    leftPressure hN u 1 i ≤ ∑ j, leftTransition hN u i j * leftPressure hN u 0 j := by
  have hl (a : Fin (2*middle k)) : 0 ≤ stress (weights k) 1 (state k u) a := by
    rw [stress, pressure_matrix]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (stiffness_nonneg _ _ _ _ _) (hx.adjacent j).1.le
  exact predicted_half_stage (K := stiffness (weights k) 1 (state k u))
    (v := mobility (weights k) 1 (state k u)) hk zero_lt_one hN u 1
    (fun s hs => by rw [show s = 0 by omega]; exact ⟨rfl,rfl⟩)
    (block_closed hk hr hx hs hN)
    (fun s hs => by rw [show s = 0 by omega]; exact hl _) 0 (by decide) i

theorem Cap.tentative (h : Cap hN u) (hk : 0 < k) (hr : r ≤ k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u))
    (i : Fin (N+1)) : leftPressure hN u 1 i ≤ (q:ℝ)+3/5 := by
  have hmix := mix_plan hk hr hx hs hN (classify_full hk hr hx hs)
    (classify_half hk hr hx hs hN)
  have hsum : (∑ j, leftTransition hN u i j) = 1 := half_row_sum _ _ _ i
  refine (leftPressure_upper_step hk hr hx hs hN i).trans ?_
  rcases h with h|⟨a,b,hab,hn,hhi,hrest⟩
  · calc
      _ ≤ ∑ j, leftTransition hN u i j * ((q:ℝ)+3/5) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hmix.positive i j)
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  · exact cap_row _ _ a b (hmix.positive i) hsum
      (half_influence hk hr hx hs hN a b hab hn i) hhi hrest

theorem Cap.advance (h : Cap hN u) (hk : 0 < k) (hr : r ≤ k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u))
    (heq : stiffness (weights k) 1 (state k (u+1)) =
      stiffness (weights k) 1 (state k u)) :
    Cap hN (u+1) := by
  left
  intro i
  have h₁ := h.tentative hk hr hx hs i
  unfold leftPressure oldPressure predicted at h₁ ⊢
  rw [restart_state, Nat.add_zero, heq]
  rw [restart_state] at h₁
  exact h₁

#print axioms SwitchRows.cap
#print axioms leftPressure_upper_step
#print axioms Cap.tentative
#print axioms Cap.advance

end HK.Wire.Plan
