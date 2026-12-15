import Challenge
import PlanRates

/-! The exceptional first column of the adjoint. -/
namespace HK.Wire.Plan

variable {N k r : ℕ} {x : Fin (size k) → ℝ}

theorem mass_front (j : Fin (size k)) (hj : j.val ≤ 3) :
    weights k j = leftMass k j.val := by
  have h : 8 ≤ middle k := by unfold middle; omega
  unfold weights
  rw [min_eq_left (by omega : j.val ≤ 2*middle k-j.val)]

theorem heard_first (hr : r ≤ k) (hx : UnitGeometry x) (hs : OnlySkips k r x)
    (i : Fin (size k)) (hi : i.val = 1) :
    (∑ a ∈ heard 1 x i, (weights k a:ℝ)) = (crowd k:ℝ)+1+q := by
  have h : 8 ≤ middle k := by unfold middle; omega
  let a : Fin (size k) := ⟨0, by unfold size; omega⟩
  let b : Fin (size k) := ⟨2, by unfold size; omega⟩
  have ha : a.val = 0 := rfl
  have hb : b.val = 2 := rfl
  have he : heard 1 x i = {a,i,b} := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hj
      rcases (hx.heard_iff i j).mp hj with hh | ⟨hh,_⟩
      · omega
      · obtain ⟨u,hu,he⟩ := hs i j (by omega) hj
        unfold middle at he
        omega
    · intro hj
      exact (hx.heard_iff i j).mpr (.inl (by omega))
  rw [he, Finset.sum_insert (by simp [show a ≠ i by omega,show a ≠ b by omega]),
    Finset.sum_insert (by simpa using (show i ≠ b by omega)), Finset.sum_singleton,
    mass_front a (by omega), mass_front i (by omega), mass_front b (by omega), ha, hi, hb]
  simp [leftMass, add_assoc]

theorem mobility_first (hr : r ≤ k) (hx : UnitGeometry x) (hs : OnlySkips k r x)
    (i : Fin (size k)) (hi : i.val = 1) :
    mobility (weights k) 1 x i = 1/((crowd k:ℝ)+1+q) := by
  rw [mobility]
  erw [heard_first hr hx hs i hi, mass_front i (by omega), hi]
  simp [leftMass, one_div]

theorem endpoint_row {K : Matrix (Fin (N+1)) (Fin (N+1)) ℝ}
    {v : Fin (N+1+1) → ℝ} (hk : 0 < k)
    (hK : ∀ j, K 0 j = if j = 0 then (crowd k:ℝ) else 0)
    (hL : v (0 : Fin (N+1)).castSucc = 0)
    (hR : v (0 : Fin (N+1)).succ = 1/((crowd k:ℝ)+1+q))
    (j : Fin (N+1)) :
    operator K v 0 j = if j = 0 then ((q:ℝ)+1)/((crowd k:ℝ)+1+q)
      else if j.val = 1 then (crowd k:ℝ)/((crowd k:ℝ)+1+q) else 0 := by
  have hm : 0 < (crowd k:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < q)
    (crowd_ge_q hk))
  rw [operator_ordinary v 0 hK j, hL, hR, Fin.val_zero, if_neg (by omega : j.val+1 ≠ 0)]
  split_ifs <;> first | rfl | (field_simp <;> ring)

theorem endpoint_column {W : Fin (N+1) → ℝ}
    {P : Matrix (Fin (N+1)) (Fin (N+1)) ℝ} (hk : 0 < k)
    (hW : W 0 = 1/(crowd k:ℝ))
    (hpos : ∀ i, 0 < W i)
    (hwlo : ∀ i, i ≠ 0 → 1/(3*(q:ℝ)) ≤ W i)
    (hP : ∀ j, P 0 j = if j = 0 then ((q:ℝ)+1)/((crowd k:ℝ)+1+q)
      else if j.val = 1 then (crowd k:ℝ)/((crowd k:ℝ)+1+q) else 0)
    (i : Fin (N+1)) : W 0 * P 0 i ≤ W i * (1/200) := by
  have hq : 1 ≤ (q:ℝ) := by norm_num [q]
  have hm := large_crowd hk
  have hq' : 0 < (q:ℝ) := by linarith only [hq]
  have hm' : 0 < (crowd k:ℝ) := by linarith only [hm,hq]
  rw [hP]
  split
  · next hi =>
    subst i
    apply mul_le_mul_of_nonneg_left _ (hpos 0).le
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hm,hq]
  · next hi =>
    split
    · rw [hW, ← mul_div_assoc, one_div_mul_cancel hm'.ne']
      calc
        _ ≤ 1/(3*(q:ℝ)) * (1/200) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [hm,hq]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hwlo i hi) (by positivity)
    · rw [mul_zero]
      exact mul_nonneg (hpos i).le (by positivity)

#print axioms mass_front
#print axioms heard_first
#print axioms mobility_first
#print axioms endpoint_row
#print axioms endpoint_column

end HK.Wire.Plan
