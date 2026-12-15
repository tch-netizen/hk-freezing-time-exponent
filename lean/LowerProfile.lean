import Challenge
import WireMirror
import Endpoint

/-! Pressure comparison anchored at the last designated right gap.
The finite estimates include site one, which hears the endpoint crowd. -/

noncomputable section
namespace HK.Wire.Plan

variable {k N u r : ℕ}

def anchor (k : ℕ) : ℕ := middle k - 4

def lowerSlope (k : ℕ) : ℝ := 2*(q:ℝ)/(crowd k:ℝ)^2

def lowerSites (k : ℕ) (i : Fin (2*middle k)) : Finset (Fin (2*middle k)) :=
  Finset.univ.filter fun j => i.val < j.val ∧ j.val ≤ anchor k

def lowerProfile (k u : ℕ) (i : Fin (2*middle k)) : ℝ :=
  (q:ℝ) - lowerSlope k *
    ∑ j ∈ lowerSites k i, unitInertia (weights k) (state k u) j.castSucc

/-- The comparison is needed only below the anchor. The pressure at
and beyond the anchor comes separately from the unopened-pair condition. -/
def Lower (hN : N+1 = middle k) (u : ℕ) : Prop :=
  ∀ i : Fin (N+1), i.val < anchor k →
    lowerProfile k u (halfGap (half_length hN) i) ≤ leftPressure hN u 0 i

theorem anchor_eq (k : ℕ) : anchor k = 4+2*pads k+4*k := by
  unfold anchor middle
  omega

theorem lowerProfile_le (k u : ℕ) (i : Fin (2*middle k)) : lowerProfile k u i ≤ (q:ℝ) := by
  unfold lowerProfile lowerSlope unitInertia
  exact sub_le_self _ (by positivity)

private theorem crowd_pads (k : ℕ) : (crowd k:ℝ) = 1000*(q:ℝ)*pads k := by
  have h : crowd k = 1000*q*pads k := by
    unfold crowd crowdScale pads
    rw [mul_assoc]
  exact_mod_cast h

private theorem middle_bound (hk : 0 < k) : ((2*middle k:ℕ):ℝ) ≤ 28*(pads k:ℝ) := by
  have hp : k ≤ pads k := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < q))
  exact_mod_cast (show 2*middle k ≤ 28*pads k by unfold middle; omega)

private theorem lower_sum_upper (hk : 0 < k) (hr : r ≤ k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u))
    (i : Fin (2*middle k)) :
    (∑ j ∈ lowerSites k i, unitInertia (weights k) (state k u) j.castSucc) ≤
      2*(crowd k:ℝ) + 28*(pads k:ℝ)*(8*(q:ℝ)^2) := by
  have hm : 8 ≤ middle k := by unfold middle; omega
  let a : Fin (2*middle k) := ⟨1, by omega⟩
  have ha : a.val = 1 := rfl
  let G (j : Fin (2*middle k)) := (if j = a then 2*(crowd k:ℝ) else 0) + 8*(q:ℝ)^2
  have hpoint (j : Fin (2*middle k)) (hj : j ∈ lowerSites k i) :
      unitInertia (weights k) (state k u) j.castSucc ≤ G j := by
    obtain ⟨hl,hu⟩ := (Finset.mem_filter.mp hj).2
    unfold anchor at hu
    have hval : j.castSucc.val = j.val := rfl
    by_cases he : j = a
    · have hj1 : j.castSucc.val = 1 := hval.trans ((congrArg Fin.val he).trans ha)
      unfold G unitInertia
      rw [if_pos he]
      erw [heard_first hr hx hs j.castSucc hj1, mass_front j.castSucc (by omega), hj1]
      have hw : leftMass k 1 = 1 := by simp [leftMass]
      rw [hw, Nat.cast_one, one_mul]
      have hq : 1 ≤ (q:ℝ) := by norm_num [q]
      linarith only [large_crowd hk, hq, sq_nonneg (q:ℝ)]
    · unfold G
      rw [if_neg he, zero_add]
      exact window_inertia hx hs j.castSucc (by omega) (by omega)
  calc
    _ ≤ ∑ j ∈ lowerSites k i, G j := Finset.sum_le_sum hpoint
    _ ≤ ∑ j, G j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => by unfold G; split <;> positivity)
    _ = 2*(crowd k:ℝ) + ((2*middle k:ℕ):ℝ)*(8*(q:ℝ)^2) := by
      simp only [G, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (middle_bound hk) (by positivity))

/-- The constants of the integer family suffice already for every positive
`k`. A coarse count over twice the half-length stays within the budget. -/
theorem lowerProfile_floor (hk : 0 < k) (hr : r ≤ k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u))
    (i : Fin (2*middle k)) : floorPressure k ≤ lowerProfile k u i := by
  have hm : 0 < (crowd k:ℝ) := Nat.cast_pos.mpr
    ((by decide : 0 < q).trans_le (crowd_ge_q hk))
  unfold lowerProfile lowerSlope floorPressure
  apply sub_le_sub_left
  refine (mul_le_mul_of_nonneg_left (lower_sum_upper hk hr hx hs i) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hm, sq (crowd k:ℝ),
    ← mul_assoc (_ / 2)]
  apply mul_le_mul_of_nonneg_right _ hm.le
  rw [crowd_pads]
  norm_num [q]
  linarith only [Nat.cast_nonneg (α := ℝ) (pads k)]

private theorem lower_sum_initial (hk : 0 < k) (i : Fin (2*middle k)) (hi : i.val ≤ 1) :
    (pads k:ℝ)*(q:ℝ) ≤
      ∑ j ∈ lowerSites k i, unitInertia (weights k) (state k 0) j.castSucc := by
  have hm : middle k = 8+2*pads k+4*k := rfl
  let e (t : Fin (pads k)) : Fin (2*middle k) := ⟨t.val+2, by omega⟩
  have he (t) : (e t).val = t.val+2 := rfl
  have hinj : Function.Injective e := by
    intro a b hab
    have hv : (e a).val = (e b).val := congrArg Fin.val hab
    rw [he,he] at hv
    exact Fin.ext (by omega)
  have hsub : Finset.univ.image e ⊆ lowerSites k i := by
    intro j hj
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he,anchor_eq]; omega⟩
  let M (j : Fin (2*middle k)) := unitInertia (weights k) (state k 0) j.castSucc
  have hM (t : Fin (pads k)) : (q:ℝ) ≤ M (e t) := by
    have ht := (product_band (e t) (by rw [he]; omega) (by rw [he]; omega)).1
    have hnear : (e t).succ ∈ heard 1 (state k 0) (e t).castSucc :=
      (heard_initial hk _ _).mpr (by simp; omega)
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact Finset.single_le_sum (f := fun a => (weights k a:ℝ))
      (fun _ _ => Nat.cast_nonneg _) hnear
  calc
    _ = ∑ _ : Fin (pads k), (q:ℝ) := by simp
    _ ≤ ∑ t, M (e t) := Finset.sum_le_sum (fun t _ => hM t)
    _ = ∑ j ∈ Finset.univ.image e, M j := (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
    _ ≤ ∑ j ∈ lowerSites k i, M j := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => zero_le_one.trans (one_le_unitInertia (weights_pos hk) _ _))

theorem lower_initial (hk : 0 < k) (hN : N+1 = middle k) : Lower hN 0 := by
  intro i _
  let a := halfGap (half_length hN) i
  have ha : a.val < middle k := i.isLt.trans_le hN.le
  change lowerProfile k 0 a ≤ oldPressure k 0 0 a
  rw [pressure_zero]
  change lowerProfile k 0 a ≤ stress (weights k) 1 (initial k) a
  rw [initial_stress hk, min_eq_left (by omega : a.val ≤ 2*middle k-1-a.val)]
  split
  · next hi =>
    have hm : 0 < (crowd k:ℝ) := Nat.cast_pos.mpr
      ((by decide : 0 < q).trans_le (crowd_ge_q hk))
    unfold lowerProfile lowerSlope
    apply sub_le_sub_left
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower_sum_initial hk a hi) (by positivity))
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hm (by positivity), one_mul, sq (crowd k:ℝ)]
    apply mul_le_mul_of_nonneg_right _ hm.le
    rw [crowd_pads]
    norm_num [q]
    linarith only [Nat.cast_nonneg (α := ℝ) (pads k)]
  · exact (lowerProfile_le _ _ _).trans (le_add_of_nonneg_right (by positivity))

variable {hN : N+1 = middle k}

theorem Lower.on_left (h : Lower hN u)
    (htail : ∀ i : Fin (N+1), anchor k ≤ i.val → (q:ℝ) ≤ leftPressure hN u 0 i)
    (a : Fin (2*middle k)) (ha : a.val < middle k) :
    lowerProfile k u a ≤ stress (weights k) 1 (state k u) a := by
  let i : Fin (N+1) := ⟨a.val, ha.trans_le hN.ge⟩
  rw [← pressure_zero]
  rcases lt_or_ge a.val (anchor k) with hi|hi
  · exact h i hi
  · exact (lowerProfile_le k u a).trans (htail i hi)

theorem Lower.floor (h : Lower hN u) (hk : 0 < k) (hr : r < k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u))
    (htail : ∀ i : Fin (N+1), anchor k ≤ i.val → (q:ℝ) ≤ leftPressure hN u 0 i)
    (a : Fin (2*middle k)) : floorPressure k ≤ stress (weights k) 1 (state k u) a := by
  have hl (i : Fin (2*middle k)) (hi : i.val < middle k) :=
    (lowerProfile_floor hk hr.le hx hs i).trans (h.on_left htail i hi)
  by_cases ha : a.val < middle k
  · exact hl a ha
  · rw [← stress_rev hk]
    exact hl a.rev (by rw [Fin.val_rev]; omega)

#print axioms anchor_eq
#print axioms lowerProfile_le
#print axioms lowerProfile_floor
#print axioms lower_initial
#print axioms Lower.on_left
#print axioms Lower.floor

end HK.Wire.Plan
end
