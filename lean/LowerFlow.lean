import Challenge
import LowerProfile
import Blocks

/-! The comparison profile has constant interior velocity, and an endpoint
velocity no larger than that constant. This is a subsolution at each gap
strictly below the anchor. -/

noncomputable section
namespace HK.Wire.Plan

variable {k r u : ℕ} {x : Fin (size k) → ℝ}

theorem mobility_endpoint (hr : r ≤ k) (hx : UnitGeometry x) (hs : OnlySkips k r x) :
    mobility (weights k) 1 x 0 = 1/((crowd k:ℝ)*((crowd k:ℝ)+1)) := by
  letI : NeZero (size k) := ⟨by unfold size; omega⟩
  have hm : 8 ≤ middle k := by unfold middle; omega
  let a : Fin (size k) := ⟨1, by unfold size; omega⟩
  have ha : a.val = 1 := rfl
  have hz : (0 : Fin (size k)).val = 0 := rfl
  have he : heard 1 x 0 = {0,a} := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hj
      rcases (hx.heard_iff _ _).mp hj with h | ⟨h,_⟩
      · omega
      · have hh := (hs.bounds hr 0 j (by omega) hj).1
        omega
    · intro hj
      exact (hx.heard_iff _ _).mpr (.inl (by omega))
  have hw : weights k 0 = crowd k := by simp [weights,leftMass]
  have hwa : weights k a = 1 := by rw [mass_front a (by omega), ha]; simp [leftMass]
  unfold mobility
  erw [he, Finset.sum_insert (show (0 : Fin (size k)) ∉ ({a} : Finset _) by
    simp only [Finset.mem_singleton]; omega), Finset.sum_singleton, hw, hwa]
  rw [Nat.cast_one, one_div]

private theorem endpoint_ordinary (_hr : r ≤ k) (hx : UnitGeometry x) (hs : OnlySkips k r x)
    (i : Fin (2*middle k)) (hi : i.val = 0) (j : Fin (2*middle k)) :
    stiffness (weights k) 1 x i j = if j = i then (crowd k:ℝ) else 0 := by
  have hf : ∀ a, a < r → ∀ t : ℕ,
      t = 7+2*pads k+4*a ∨ t+2+(7+2*pads k+4*a) = 2*middle k →
      t ≤ i.val → i.val ≤ t+1 → False := by
    unfold middle
    intros
    omega
  rw [unpaired_stiffness hx hs i hf j, at_front i (by omega), if_pos hi]

private theorem endpoint_diagonal {m Q : ℝ} (hm : 0 < m) (hQ : 0 < Q) :
    0 ≤ 1-m*(1/(m*(m+1)))-m*(1/(m+1+Q)) := by
  have he : 1-m*(1/(m*(m+1))) = m/(m+1) := by field_simp; ring
  rw [he, ← mul_div_assoc, mul_one]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_left hm.le (by positivity) (by linarith))

/-- The true loaded row at zero is nonnegative, before any suppression
of endpoint motion. The remaining left rows use the local row formulas. -/
theorem left_full_nonneg (hk : 0 < k) (hr : r ≤ k)
    (hx : UnitGeometry x) (hs : OnlySkips k r x)
    (i : Fin (2*middle k)) (hi : i.val < middle k) (j : Fin (2*middle k)) :
    0 ≤ operator (stiffness (weights k) 1 x) (mobility (weights k) 1 x) i j := by
  have hm : 8 ≤ middle k := by unfold middle; omega
  by_cases hz : i.val = 0
  · have h₀ : i.castSucc = 0 := Fin.ext hz
    have h₁ : i.succ.val = 1 := by rw [Fin.val_succ,hz]
    rw [operator_ordinary _ i (endpoint_ordinary hr hx hs i hz) j, h₀,
      mobility_endpoint hr hx hs, mobility_first hr hx hs i.succ h₁]
    have hq : 0 < (q:ℝ) := by norm_num [q]
    have hc : 0 < (crowd k:ℝ) := hq.trans_le (Nat.cast_le.mpr (crowd_ge_q hk))
    split_ifs <;> first | exact endpoint_diagonal hc hq | positivity
  · exact (rates_of_class hk hx hs i i rfl (by omega) (by omega) rfl
      (.inl rfl) (classify_full hk hr hx hs i)).1 j

/-- Before the last activation the anchor is an ordinary gap. A row
strictly to its left therefore uses only stiffness columns on the left. -/
theorem lower_columns (hr : r < k) (hx : UnitGeometry x) (hs : OnlySkips k r x)
    (i j : Fin (2*middle k)) (hi : i.val < anchor k)
    (hn : stiffness (weights k) 1 x i j ≠ 0) : j.val < anchor k := by
  have hb := mt (stiffness_far_zero (weights k) hx.near hx.far i j) hn
  by_contra hh
  have hj : j.val = anchor k := by omega
  have hf : ∀ a, a < r → ∀ t : ℕ,
      t = 7+2*pads k+4*a ∨ t+2+(7+2*pads k+4*a) = 2*middle k →
      t ≤ j.val → j.val ≤ t+1 → False := by
    rw [anchor_eq] at hj
    unfold middle
    intros
    omega
  apply hn
  rw [stiffness_symm, unpaired_stiffness hx hs j hf, if_neg (by omega : i ≠ j)]

theorem lower_profile_diff (k u : ℕ) (a b : Fin (2*middle k))
    (hab : b.val = a.val+1) (hb : b.val ≤ anchor k) :
    lowerProfile k u b - lowerProfile k u a =
      lowerSlope k * unitInertia (weights k) (state k u) b.castSucc := by
  have he : lowerSites k a = insert b (lowerSites k b) := by
    ext j
    simp only [lowerSites, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hne : b ∉ lowerSites k b := by simp [lowerSites]
  rw [lowerProfile, lowerProfile, he, Finset.sum_insert hne]
  ring

theorem lower_velocity (hk : 0 < k) (u : ℕ) (a : Fin (2*middle k))
    (ha : a.val < anchor k) :
    mobility (weights k) 1 (state k u) a.succ * divergence (lowerProfile k u) a.succ =
      lowerSlope k := by
  have hm : 8 ≤ middle k := by unfold middle; omega
  let b : Fin (2*middle k) := ⟨a.val+1, by unfold anchor at ha; omega⟩
  have hab : a.succ = b.castSucc := Fin.ext rfl
  rw [divergence_inside (lowerProfile k u) a b hab, lower_profile_diff k u a b rfl ha,
    hab, mul_left_comm, mobility_mul_unitInertia (weights_pos hk), mul_one]

private theorem divergence_first {n : ℕ} (F : Fin n → ℝ) (i : Fin n) (hi : i.val = 0) :
    divergence F 0 = F i := by
  have h (j : Fin n) : j.castSucc = 0 ↔ j = i :=
    ⟨fun hj => Fin.ext ((congrArg (@Fin.val (n+1)) hj).trans hi.symm),
      by rintro rfl; exact Fin.ext hi⟩
  simp [divergence, incidence, h, ite_mul]

theorem lower_velocity_left (hk : 0 < k) (hr : r ≤ k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u))
    (a : Fin (2*middle k)) (ha : a.val < anchor k) :
    mobility (weights k) 1 (state k u) a.castSucc *
      divergence (lowerProfile k u) a.castSucc ≤ lowerSlope k := by
  by_cases hz : a.val = 0
  · rw [show a.castSucc = 0 from Fin.ext hz, divergence_first _ a hz,
      mobility_endpoint hr hx hs]
    have hq : 0 < (q:ℝ) := by norm_num [q]
    have hm := hq.trans_le (Nat.cast_le.mpr (crowd_ge_q hk) : (q:ℝ) ≤ crowd k)
    refine (mul_le_mul_of_nonneg_left (lowerProfile_le k u a) (by positivity)).trans ?_
    unfold lowerSlope
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_pos hq hm, mul_pos hq (sq_pos_of_pos hm)]
  · let b : Fin (2*middle k) := ⟨a.val-1, by omega⟩
    have he : b.succ = a.castSucc := Fin.ext (Nat.sub_add_cancel (by omega : 1 ≤ a.val))
    rw [← he, lower_velocity hk u b (by change a.val-1 < anchor k; omega)]

theorem lower_subsolution (hk : 0 < k) (hr : r < k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u))
    (i : Fin (2*middle k)) (hi : i.val < anchor k) :
    lowerProfile k u i ≤ ∑ j,
      operator (stiffness (weights k) 1 (state k u)) (mobility (weights k) 1 (state k u))
        i j * lowerProfile k u j := by
  rw [operator_apply]
  apply (le_sub_self_iff _).mpr
  refine Finset.sum_nonpos fun j _ => ?_
  by_cases he : stiffness (weights k) 1 (state k u) i j = 0
  · rw [he, zero_mul]
  have hj := lower_columns hr hx hs i j hi he
  rw [lower_velocity hk u j hj]
  exact mul_nonpos_of_nonneg_of_nonpos (stiffness_nonneg _ _ _ _ _)
    (sub_nonpos.mpr (lower_velocity_left hk hr.le hx hs j hj))

#print axioms mobility_endpoint
#print axioms left_full_nonneg
#print axioms lower_columns
#print axioms lower_profile_diff
#print axioms lower_velocity
#print axioms lower_velocity_left
#print axioms lower_subsolution

end HK.Wire.Plan
end
