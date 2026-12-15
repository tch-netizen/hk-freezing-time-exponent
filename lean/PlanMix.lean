import Challenge
import Endpoint

/-! From the local forms of the physical rows to the two estimates
needed on a whole stage, including the exceptional endpoint. -/
noncomputable section
namespace HK.Wire.Plan

variable {N k r : ℕ} {x : Fin (size k) → ℝ}

def RowClasses {n : ℕ} (k : ℕ) (e : Fin n → Fin (2*middle k))
    (K : Matrix (Fin n) (Fin n) ℝ) (v : Fin (n+1) → ℝ) : Prop :=
  ∀ i, (∀ j, K i j = if j = i then (weights k (e i).castSucc:ℝ) * weights k (e i).succ
        else 0) ∨ (∃ g, PairRows K v i g) ∨ ∃ f, PairRows K v f i

abbrev FullRows (k : ℕ) (x : Fin (size k) → ℝ) :=
  RowClasses k id (stiffness (weights k) 1 x) (mobility (weights k) 1 x)

abbrev LeftRows (hN : N+1 = middle k) (x : Fin (size k) → ℝ) :=
  let e := halfGap (half_length hN)
  RowClasses k e ((stiffness (weights k) 1 x).submatrix e e)
    (halfMobility (half_length hN) (mobility (weights k) 1 x))

theorem row_window {i g : Fin (2*middle k)} (hk : 2 ≤ k) (hr : r < k)
    (hi : i.val = 7+2*pads k+4*r) (hg : i.val = g.val+3)
    (hx : UnitGeometry x) (hs : OnlySkips k r x) (hf : FullRows k x) :
    WindowData k (weights k) x i g := by
  apply plan_window hk hr hi hg hx hs
  intro a ha ha'
  exact (rates_of_class (by omega : 0 < k) hx hs a a rfl (by omega) (by omega)
    rfl (.inl rfl) (hf a)).1

theorem band_weight (hf : FullRows k x)
    (i : Fin (2*middle k)) (hi : 1 ≤ i.val) (hi' : i.val+3 ≤ 2*middle k) :
    1/(3*(q:ℝ)) ≤ wireWeight (weights k) x i ∧ wireWeight (weights k) x i ≤ 1/(q:ℝ) := by
  have hq : 0 < (q:ℝ) := by norm_num [q]
  apply wireWeight_bounds hq
  · rcases hf i with h|⟨g,h⟩|⟨f,h⟩
    · simpa only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true, id_eq] using
        (product_band i hi hi').1
    · rw [h.sums.1]; norm_num [q,c]
    · rw [h.sums.2]; norm_num [q,c]
  · rcases hf i with h|⟨g,h⟩|⟨f,h⟩
    · simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true, id_eq]
      exact (product_band i hi hi').2.trans (by norm_num [q])
    · rw [h.sums.1]; norm_num [q,c]
    · rw [h.sums.2]; norm_num [q,c]

theorem mix_plan (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) (hN : N+1 = middle k)
    (hf : FullRows k x) (hl : LeftRows hN x) :
    MixingData (halfOperator (half_length hN) (stiffness (weights k) 1 x)
       (mobility (weights k) 1 x))
       (fun i => wireWeight (weights k) x (halfGap (half_length hN) i)) := by
  let e := halfGap (half_length hN)
  let K := stiffness (weights k) 1 x
  let P := halfOperator (half_length hN) K (mobility (weights k) 1 x)
  let W := fun i => wireWeight (weights k) x (e i)
  have hm : 8 ≤ middle k := by unfold middle; omega
  have h0 : (0 : Fin (N+1)).val = 0 := rfl
  have he (i) : (e i).val = i.val := rfl
  have hne (i : Fin (N+1)) (hi : i ≠ 0) : 1 ≤ (e i).val ∧ (e i).val+3 ≤ 2*middle k := by
    rw [he]
    omega
  have hrate (i : Fin (N+1)) (hi : i ≠ 0) : Rates P i := by
    have ha := hne i hi
    refine rates_of_class hk hx hs i (e i) (he i) ha.1 ha.2 ?_ ?_ (hl i)
    · exact halfMobility_inside _ _ i.castSucc (by simp; omega) (by simp)
    · by_cases hj : i.val < N
      · exact .inl (halfMobility_inside _ _ i.succ (by simp) (by simp; omega))
      · right
        have hi' : i.succ = Fin.last (N+1) := Fin.ext (by simp; omega)
        rw [hi']
        exact (halfMobility_ends _ _).2
  have hz : ∀ j, K (e 0) j = if j = e 0 then (crowd k:ℝ) else 0 := by
    rcases hf (e 0) with h|⟨g,h⟩|⟨f,h⟩
    · intro j
      rw [show K (e 0) j = _ from h j, id_eq, at_front _ (by rw [he,h0]; omega),
        if_pos (show (e 0).val = 0 from rfl)]
    · have hh := h.lo
      rw [he,h0] at hh
      omega
    · have hh := h.next
      rw [he,h0] at hh
      omega
  have hwz : W 0 = 1/(crowd k:ℝ) := by
    change (∑ j, K (e 0) j)⁻¹ = _
    simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_div]
  have hpz (j : Fin (N+1)) : P 0 j =
      if j = 0 then ((q:ℝ)+1)/((crowd k:ℝ)+1+q)
      else if j.val = 1 then (crowd k:ℝ)/((crowd k:ℝ)+1+q) else 0 := by
    apply endpoint_row hk _ _ _ j
    · intro b
      change K (e 0) (e b) = _
      have hinj : Function.Injective e := halfGap_injective _
      simp only [hz, hinj.eq_iff]
    · exact (halfMobility_ends _ _).1
    · rw [halfMobility_inside _ _ _ (by simp) (by simp; omega)]
      exact mobility_first hr hx hs _ rfl
  have hbw (i : Fin (N+1)) (hi : i ≠ 0) := band_weight hf (e i) (hne i hi).1 (hne i hi).2
  have hwlo (i : Fin (N+1)) (hi : i ≠ 0) : 1/(3*(q:ℝ)) ≤ W i := (hbw i hi).1
  change MixingData P W
  refine ⟨?_,hwlo,?_,endpoint_column hk hwz
    (fun _ => wireWeight_pos (weights_pos hk) hx _) hwlo hpz,fun i hi => (hrate i hi).2.1,?_⟩
  · intro i j
    by_cases hi : i = 0
    · rw [hi,hpz]
      split_ifs <;> positivity
    exact (hrate i hi).1 j
  · intro i
    by_cases hi : i = 0
    · rw [hi,hwz]
      exact one_div_le_one_div_of_le (by norm_num [q]) (Nat.cast_le.mpr (crowd_ge_q hk))
    exact (hbw i hi).2
  · intro i j hi hj
    exact (hrate j (by omega)).2.2 i hj.symm (by omega)

#print axioms row_window
#print axioms band_weight
#print axioms mix_plan

end HK.Wire.Plan
end
