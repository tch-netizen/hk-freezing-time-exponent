import Challenge
import LowerFlow

/-! The pressure floor holds up to the tentative step on the original
graph. Graph enlargement can then only improve the comparison. -/

namespace HK.Wire

variable {n : ℕ} {x y : Fin (n+1) → ℝ}

theorem unitInertia_mono (w : Fin (n+1) → ℕ)
    (hadd : ∀ a, heard 1 x a ⊆ heard 1 y a) (a : Fin (n+1)) :
    unitInertia w x a ≤ unitInertia w y a :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (hadd a)
    (fun _ _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem stiffness_mono (w : Fin (n+1) → ℕ)
    (hadd : ∀ a, heard 1 x a ⊆ heard 1 y a) (i j : Fin n) :
    stiffness w 1 x i j ≤ stiffness w 1 y i j := by
  have hl (a b : Fin (n+1)) : link w 1 x a b ≤ link w 1 y a b := by
    by_cases he : |x b - x a| ≤ 1
    · have he' : |y b - y a| ≤ 1 :=
        (Finset.mem_filter.mp (hadd a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))).2
      rw [link, link, if_pos he, if_pos he']
    · rw [link, if_neg he, link]
      split <;> positivity
  have hspan (a b : Fin (n+1)) (t : Fin n) : 0 ≤ spans a b t := by
    unfold spans
    split <;> norm_num
  simp only [stiffness, Matrix.of_apply]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hl a b) (hspan a b i)) (hspan a b j)

#print axioms unitInertia_mono
#print axioms stiffness_mono

namespace Plan

variable {k N r u : ℕ} {hN : N+1 = middle k}

theorem oldPressure_one (hk : 0 < k) (u : ℕ) (i : Fin (2*middle k)) :
    oldPressure k u 1 i =
      ∑ j, operator (stiffness (weights k) 1 (state k u))
        (mobility (weights k) 1 (state k u)) i j * stress (weights k) 1 (state k u) j := by
  rw [oldPressure, predicted, evolve]
  exact tentative_flow (weights_pos hk) zero_lt_one (state k u) i

/-- Use the current graph for one more update regardless of the next
graph. No pressure from the right half is needed for these rows. -/
theorem Lower.compare (h : Lower hN u) (hk : 0 < k) (hr : r < k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u))
    (htail : ∀ i : Fin (N+1), anchor k ≤ i.val → (q:ℝ) ≤ leftPressure hN u 0 i)
    (i : Fin (2*middle k)) (hi : i.val < anchor k) :
    lowerProfile k u i ≤ oldPressure k u 1 i := by
  rw [oldPressure_one hk]
  refine (lower_subsolution hk hr hx hs i hi).trans (Finset.sum_le_sum fun j _ => ?_)
  unfold anchor at hi
  by_cases he : operator (stiffness (weights k) 1 (state k u))
      (mobility (weights k) 1 (state k u)) i j = 0
  · rw [he, zero_mul, zero_mul]
  have hj := operator_support (stiffness_far_zero (weights k) hx.near hx.far) i j he
  exact mul_le_mul_of_nonneg_left (h.on_left htail j (by omega))
    (left_full_nonneg hk hr.le hx hs i (by omega) j)

/-- At the anchor and beyond it, use the stochastic rows and the current
global floor. Even the tentative last switch needs no future suffix bound. -/
theorem Lower.tentative (h : Lower hN u) (hk : 0 < k) (hr : r < k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u))
    (htail : ∀ i : Fin (N+1), anchor k ≤ i.val → (q:ℝ) ≤ leftPressure hN u 0 i)
    (a : Fin (2*middle k)) : floorPressure k ≤ oldPressure k u 1 a := by
  refine left_extend hk hN u 1 ?_ a
  intro j
  let i := halfGap (half_length hN) j
  have hi : i.val < middle k := j.isLt.trans_le hN.le
  change floorPressure k ≤ oldPressure k u 1 i
  rcases lt_or_ge i.val (anchor k) with hb|hb
  · exact (lowerProfile_floor hk hr.le hx hs i).trans (h.compare hk hr hx hs htail i hb)
  rw [anchor_eq] at hb
  let P := operator (stiffness (weights k) 1 (state k u)) (mobility (weights k) 1 (state k u))
  have hrow : (∑ j, P i j) = 1 := operator_interior_sum
    (stiffness_far_zero (weights k) hx.near hx.far) _ i (by omega) (by omega)
  rw [oldPressure_one hk]
  calc
    _ = ∑ j, P i j * floorPressure k := by rw [← Finset.sum_mul, hrow, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (h.floor hk hr hx hs htail j)
          (left_full_nonneg hk hr.le hx hs i hi j)

theorem lowerProfile_antitone
    (hadd : ∀ a, heard 1 (state k u) a ⊆ heard 1 (state k (u+1)) a)
    (i : Fin (2*middle k)) : lowerProfile k (u+1) i ≤ lowerProfile k u i := by
  unfold lowerProfile lowerSlope
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun j _ => unitInertia_mono (weights k) hadd j.castSucc))
    (by positivity)) _

theorem pressure_after_add (hy : UnitGeometry (state k (u+1)))
    (hadd : ∀ a, heard 1 (state k u) a ⊆ heard 1 (state k (u+1)) a)
    (i : Fin (2*middle k)) :
    oldPressure k u 1 i ≤ stress (weights k) 1 (state k (u+1)) i := by
  rw [oldPressure, predicted, stress, pressure_matrix]
  erw [restart_state]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (stiffness_mono (weights k) hadd i j) (hy.adjacent j).1.le

/-- When the graph only gains links, the inertia term lowers the
comparison profile and the new contacts raise the actual pressures. -/
theorem Lower.advance (h : Lower hN u) (hk : 0 < k) (hr : r < k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u))
    (htail : ∀ i : Fin (N+1), anchor k ≤ i.val → (q:ℝ) ≤ leftPressure hN u 0 i)
    (hy : UnitGeometry (state k (u+1)))
    (hadd : ∀ a, heard 1 (state k u) a ⊆ heard 1 (state k (u+1)) a) :
    Lower hN (u+1) := by
  intro i hi
  rw [leftPressure, pressure_zero]
  let a := halfGap (half_length hN) i
  exact (lowerProfile_antitone hadd a).trans
    ((h.compare hk hr hx hs htail a hi).trans (pressure_after_add hy hadd a))

#print axioms oldPressure_one
#print axioms Lower.compare
#print axioms Lower.tentative
#print axioms lowerProfile_antitone
#print axioms pressure_after_add
#print axioms Lower.advance

end Plan
end HK.Wire
