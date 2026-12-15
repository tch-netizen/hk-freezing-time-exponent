import Challenge
import PadStart

namespace HK.Wire.Plan

variable {k u s r N : ℕ} {hN : N+1 = middle k}

theorem pad_terminal (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u))
    (he : excess (q:ℝ) (leftWeight hN u) (leftPressure hN u s) ≤ 2/(q:ℝ)) :
    stretch k (u+s) (padEnd k) ≤ ceiling k (padEnd k) := by
  let S := Finset.range (padEnd k+1)
  let a : ℕ → Fin (N+1) := fun i => ⟨min i N,by omega⟩
  let f (i) := leftWeight hN u i * max (leftPressure hN u s i - (q:ℝ)) 0
  have hl := pad_limit k
  have ha (i : ℕ) (hi : i ∈ S) : (a i).val = i :=
    min_eq_left (by have := Finset.mem_range.mp hi; omega)
  have hinj : Set.InjOn a S := by
    intro i hi j hj hij
    exact (ha i hi).symm.trans ((congrArg Fin.val hij).trans (ha j hj))
  have hpos (i) : 0 ≤ f i :=
    mul_nonneg (wireWeight_pos (weights_pos hk) hx _).le (le_max_right _ _)
  rw [stretch_sum]
  calc
    _ ≤ ∑ j ∈ S, f (a j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ padEnd k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hj'' : halfGap (half_length hN) (a j) = cut k j :=
        Fin.ext ((ha j hj).trans (cut_val (by omega)).symm)
      dsimp only [f,leftWeight,leftPressure]
      rw [hj'', pad_weight hr hx hs hj']
      change _ ≤ (link k j)⁻¹ * max (padPull k u s j - (q:ℝ)) 0
      rw [deviation_mul hk hr hx hs hj', add_sub_cancel_left]
      exact (inv_mul_cancel_left₀ (link_pos hk j).ne' _).symm.le.trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_pos.mpr (link_pos hk j)).le)
    _ = ∑ i ∈ S.image a, f i := (Finset.sum_image hinj).symm
    _ ≤ ∑ i, f i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => hpos i)
    _ ≤ _ := he.trans (ceiling_terminal hk).le

/-- The comparison at the first two gaps suffices to keep the link
at index one within the closed listening radius. -/
theorem Upper.edge (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (h : Upper k (u+s))
    (hf : floorPressure k ≤ padPull k u s 0) (hN : N+1 = middle k)
    (i : Fin (N+1)) (hi : i.val = 1) : leftGap hN (u+s) i ≤ 1 := by
  have h1 : 1 ≤ padEnd k := by unfold padEnd; omega
  have h₀ := deviation_mul hk hr hx hs (by omega : 0 ≤ padEnd k) s
  have h₁ := deviation_mul hk hr hx hs h1 s
  rw [(link_first k).1, ← stretch_zero] at h₀
  rw [(link_first k).2, ← stretch_diff k (u+s) 0] at h₁
  have hu := h 1 h1
  rw [ceiling_one] at hu
  have hh := (endpoint_connected (crowd_pos hk) q_real h₀ h₁
    (B := debt) hf hu).2
  have hlt : 1 < middle k := by have := pad_limit k; omega
  have he : halfGap (half_length hN) i = cut k 1 := Fin.ext (hi.trans (cut_val hlt).symm)
  rw [pad_pull hr hx hs h1, (link_first k).2, mul_div_cancel_left₀ _ q_real.ne'] at hh
  rwa [leftGap, he, gaps, cut_right hlt, cut_left hlt]

#print axioms pad_terminal
#print axioms Upper.edge

end HK.Wire.Plan
