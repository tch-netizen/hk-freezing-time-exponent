import Challenge
import CompareWindow
import Wait

/-! A static certificate for the distance between two possible contacts
in an actual weighted HK trajectory. -/
namespace HK.Wire.Plan

variable {n : ℕ}

/-- All conditions refer to the graph and weights at the beginning of
the interval. The injection lists the retained gaps in arbitrary order. -/
structure WindowData (k : ℕ) (w : Fin (n+1) → ℕ) (x : Fin (n+1) → ℝ)
    (i g : Fin n) : Prop where
  spacing : i.val = g.val + 3
  isolated : ∀ a : Fin n, a.val ≤ i.val+1 → i.val ≤ a.val+1 →
    ∀ j, j ≠ a → stiffness w 1 x a j = 0
  diagonal : stiffness w 1 x i i = 2*(q:ℝ)
  stay : 1/(8*(q:ℝ)) ≤ operator (stiffness w 1 x) (mobility w 1 x) i i
  towards : ∀ a b : Fin n, g.val < a.val → a.val ≤ i.val → b.val+1 = a.val →
    1/(8*(q:ℝ)) ≤ operator (stiffness w 1 x) (mobility w 1 x) a b
  window : ∃ (l : ℕ) (e : Fin l → Fin n), l ≤ 3*(q^100*k) ∧ Function.Injective e ∧
    (∀ a, 2 ≤ (e a).val ∧ (e a).val+2 < n) ∧
    (∀ a (j : Fin (n+1)), (e a).val ≤ j.val+2 → j.val ≤ (e a).val+2 →
      unitInertia w x j ≤ 8*(q:ℝ)^2) ∧
    (∀ a j, j ∉ Set.range e → stiffness w 1 x (e a) j = 0) ∧
    (∀ a, (q:ℝ) ≤ (w (e a).castSucc:ℝ) * w (e a).succ) ∧
    (∀ a j, 0 ≤ operator (stiffness w 1 x) (mobility w 1 x) (e a) j) ∧
    (∀ j, j ∉ Set.range e →
      j.val + q^100*k ≤ i.val ∨ i.val + q^100*k ≤ j.val)

/-- A diagonal stiffness row yields an operator row supported on the
gap and the two gaps immediately beside it. -/
theorem isolated_support {K : Matrix (Fin n) (Fin n) ℝ} {v : Fin (n+1) → ℝ}
    (a : Fin n) (hiso : ∀ j, j ≠ a → K a j = 0)
    (j : Fin n) (hj : 0 < operator K v a j) :
    j.val ≤ a.val+1 ∧ a.val ≤ j.val+1 := by
  by_contra hfar
  apply (ne_of_gt hj)
  rw [operator, Matrix.sub_apply, Matrix.one_apply, if_neg (show a ≠ j by omega),
    Matrix.mul_apply, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b = a
  · subst b
    rw [laplace_far v a j (by omega), mul_zero]
  · rw [hiso b hb, zero_mul]

/-- If the tentative pressure at the target reaches the threshold, the
elapsed time exceeds the waiting bound. The graph at time `t` is unrestricted. -/
theorem window_wait {k t : ℕ} {w : Fin (n+1) → ℕ} {x : Fin (n+1) → ℝ} {i g : Fin n}
    (hk : 2 ≤ k) (hw : ∀ j, 0 < w j) (hx : UnitGeometry x)
    (hdata : WindowData k w x i g)
    (hold : ∀ s, s < t → stiffness w 1 (evolve w 1 x s) = stiffness w 1 x ∧
      mobility w 1 (evolve w 1 x s) = mobility w 1 x)
    (hfloor : ∀ s, s < t → ∀ j, floorPressure k ≤ stress w 1 (evolve w 1 x s) j)
    (hg : (q:ℝ)+1/2 ≤ stress w 1 x g)
    (hinit : ∀ j : Fin n, g.val ≤ j.val → j.val ≤ i.val+2 → (q:ℝ) < stress w 1 x j)
    (hend : predicted (stiffness w 1 x) w 1 x t i ≤ (q:ℝ)) :
    q^170*k^2 < t := by
  obtain ⟨l, e, hl, he, hint, hM, hclosed, hwprod, hp, hout⟩ := hdata.window
  have hdist := hdata.spacing
  have hlen : 4 ≤ q^100*k := Nat.mul_le_mul (show 2 ≤ q^100 by decide) hk
  have hin (a : Fin n) (hu : a.val ≤ i.val+1) (hd : i.val ≤ a.val+3) :
      a ∈ Set.range e := by
    by_contra hf
    have := hout a hf
    omega
  by_contra! hshort
  apply not_lt_of_ge hend
  by_cases ht : t ≤ 2
  · -- Only the three central rows are used. Positive parts keep other
    -- rows nonnegative without imposing any hypotheses on the crowd.
    let P := operator (stiffness w 1 x) (mobility w 1 x)
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a j => max 0 (P a j)
    have hsame (a : Fin n) (hu : a.val ≤ i.val+1) (hd : i.val ≤ a.val+1) :
        A a = P a := by
      obtain ⟨c,rfl⟩ := hin a hu (by omega)
      exact funext fun j => max_eq_right (hp c j)
    refine early_pressure i g hdist (A := A) (fun a j => le_max_left _ _) ?_ ?_
      (predicted (stiffness w 1 x) w 1 x) ?_ t ht ?_
    · intro a hu hd
      rw [hsame a hu hd]
      obtain ⟨c,rfl⟩ := hin a hu (by omega)
      exact operator_interior_sum (stiffness_far_zero w hx.near hx.far) _
        _ (hint c).1 (hint c).2
    · intro a hu hd j hj
      rw [hsame a hu hd] at hj
      exact isolated_support a (hdata.isolated a hu hd) j hj
    · intro j hu hd
      rw [predicted_true (s := 0) (show stiffness w 1 (evolve w 1 x 0) =
        stiffness w 1 x from rfl)]
      exact hinit j hu hd
    · intro s hs a hu hd
      rw [hsame a (by omega) (by omega), predicted_step hw zero_lt_one
        (hold s hs).1 (hold s hs).2]
  · obtain ⟨i',rfl⟩ := hin i (by omega) (by omega)
    obtain ⟨g',rfl⟩ := hin g (by omega) (by omega)
    let a : Fin n := ⟨(e g').val + 2, by omega⟩
    let b : Fin n := ⟨(e g').val + 1, by omega⟩
    obtain ⟨a',ha⟩ := hin a (by dsimp [a]; omega) (by dsimp [a]; omega)
    obtain ⟨b',hb⟩ := hin b (by dsimp [b]; omega) (by dsimp [b]; omega)
    have ha' : (e a').val = (e g').val + 2 := congrArg Fin.val ha
    have hb' : (e b').val = (e g').val + 1 := congrArg Fin.val hb
    refine compare_window hk hl hw hx (by omega) hshort hold he hint hM hclosed hwprod hp
      i' a' b' g' hout hdata.diagonal ?_ hdata.stay ?_ ?_ ?_ hfloor hg
    · intro j hj
      rw [stiffness_symm w 1 x (e j) (e i')]
      exact hdata.isolated _ (by omega) (by omega) _ (fun heq => hj (he heq))
    · exact hdata.towards _ _ (by omega) (by omega) (by omega)
    · exact hdata.towards _ _ (by omega) (by omega) (by omega)
    · exact hdata.towards _ _ (by omega) (by omega) (by omega)

#print axioms isolated_support
#print axioms window_wait

end HK.Wire.Plan
