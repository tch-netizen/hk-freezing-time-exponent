import Challenge
import OpenSites
import LoadedClip

/-! The first unopened pair protects all later pairs until the next
change of stiffness. On the last step all pressures are tentative. -/

namespace HK.Wire.Plan

variable {N k r u s t : ℕ}

/-- Away from the moving endpoint the one-step identity has no load.
The two matrices are needed at the old time s alone. -/
theorem leftPressure_step (hk : 0 < k) (hr : r ≤ k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u))
    (hN : N+1 = middle k)
    (hmat : stiffness (weights k) 1 (state k (u+s)) = stiffness (weights k) 1 (state k u) ∧
      mobility (weights k) 1 (state k (u+s)) = mobility (weights k) 1 (state k u))
    (i : Fin (N+1)) (hi : i ≠ 0) :
    leftPressure hN u (s+1) i = ∑ j, leftTransition hN u i j * leftPressure hN u s j := by
  let e := halfGap (half_length hN)
  let K := stiffness (weights k) 1 (state k u)
  let v := mobility (weights k) 1 (state k u)
  let y := evolve (weights k) 1 (state k u) s
  have he : stiffness (weights k) 1 y = K := by unfold y; rw [restart_state]; exact hmat.1
  have hv : mobility (weights k) 1 y = v := by unfold y; rw [restart_state]; exact hmat.2
  have hz : siteMean (weights k) 1 y (halfEnd (half_length hN)) -
      y (halfEnd (half_length hN)) = 0 := by
    unfold y
    rw [restart_state, show halfEnd (half_length hN) = centre k from Fin.ext hN]
    exact centre_velocity hk zero_lt_one (u+s)
  have hf : oldPressure k u s = stress (weights k) 1 y :=
    funext (predicted_true (s := s) (x := state k u) he)
  have hz' : v (halfEnd (half_length hN)) *
      divergence (oldPressure k u s) (halfEnd (half_length hN)) = 0 := by
    rw [hf, ← hv]
    exact (velocity_incidence (weights_pos hk) zero_lt_one y _).symm.trans hz
  have heq := half_operator_eq (half_length hN) (oldPressure k u s)
    (block_closed hk hr hx hs hN) hz' i
  rw [block_zero hk hr hx hs hN i hi, zero_mul, sub_zero] at heq
  exact (predicted_step (weights_pos hk) zero_lt_one (x := state k u) (s := s)
    he hv (e i)).trans heq

#print axioms leftPressure_step

private theorem right_open_row {K : Matrix (Fin (N+1)) (Fin (N+1)) ℝ}
    {v : Fin (N+2) → ℝ} (F : Fin (N+1) → ℝ) (f g j : Fin (N+1))
    (hg : g.val = f.val+1) (hj : j.val = g.val+1)
    (hk : ∀ l, K g l = if l = g then (c:ℝ) else 0)
    (hm : v g.castSucc = 1/((c:ℝ)*((c:ℝ)+2)))
    (hr : v g.succ = 1/((c:ℝ)+d+1))
    (hs : 2*(q:ℝ) < F f + F g) (hG : (q:ℝ) < F g) (hJ : (q:ℝ) ≤ F j) :
    (q:ℝ) < ∑ l, operator K v g l * F l := by
  have hc : 0 < (c:ℝ) := by norm_num [c]
  have hd : 1 < (d:ℝ) := by norm_num [d]
  have he : (c:ℝ)*(1/((c:ℝ)*(c+2))) = 1/((c:ℝ)+2) := by field_simp
  rw [operator_apply]
  simp only [hk, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hm, hr]
  have hfg : f.succ = g.castSucc := Fin.ext hg.symm
  have hgj : g.succ = j.castSucc := Fin.ext hj.symm
  rw [← hfg, divergence_inside F f g hfg, divergence_inside F g j hgj]
  refine lt_of_lt_of_eq (right_strict hc hd hs hG hJ) ?_
  rw [mul_sub (c:ℝ), ← mul_assoc, he]
  ring

variable {hN : N+1 = middle k}

/-- The first open pair has the ordinary centre and right mobility.
Its right pressure has the strict lower bound even if the left entry
is below threshold. -/
private theorem strict_right (hr : r < k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (hN : N+1 = middle k)
    (F : Fin (N+1) → ℝ) (f g : Fin (N+1))
    (hf : f.val = 7+2*pads k+4*r) (hg : g.val = f.val+1)
    (htotal : 2*(q:ℝ) < F f + F g) (htail : ∀ i, g ≤ i → (q:ℝ) < F i) :
    (q:ℝ) < ∑ l, leftTransition hN u g l * F l := by
  have hm : middle k = 8+2*pads k+4*k := rfl
  let j : Fin (N+1) := ⟨g.val+1, by omega⟩
  let e := halfGap (half_length hN)
  let y : Fin (size k) := (e j).succ
  have hgm : g.castSucc.val = g.val := rfl
  have hgs : g.succ.val = g.val+1 := rfl
  obtain ⟨hmob,hrmob⟩ := open_site_mobility hr hx hs (e f).castSucc (e g).castSucc
    (e g).succ y hf hg rfl rfl
  unfold leftTransition halfOperator
  refine right_open_row F f g j hg rfl ?_ ?_ ?_ htotal (htail g le_rfl)
    (htail j (Nat.le_succ _)).le
  · intro l
    rw [Matrix.submatrix_apply, open_pair_rows le_rfl hr hx hs hN f g hf hg g (Or.inr rfl)]
    simp only [(halfGap_injective (half_length hN)).eq_iff]
  · rw [halfMobility_inside _ _ g.castSucc (by omega) (by omega)]
    exact hmob
  · rw [halfMobility_inside _ _ g.succ (by omega) (by omega)]
    exact hrmob

/-- All later rows are ordinary, and none reaches back past g. -/
private theorem strict_beyond (hk : 0 < k) (hr : r < k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (hN : N+1 = middle k)
    (F : Fin (N+1) → ℝ) (f g : Fin (N+1))
    (hf : f.val = 7+2*pads k+4*r) (hg : g.val = f.val+1)
    (htail : ∀ i, g ≤ i → (q:ℝ) < F i) (i : Fin (N+1)) (hi : g < i) :
    (q:ℝ) < ∑ l, leftTransition hN u i l * F l := by
  have hp := (mix_plan hk hr.le hx hs hN (classify_full hk hr.le hx hs)
    (classify_half hk hr.le hx hs hN)).positive
  refine strict_suffix_row F (leftTransition hN u i) g (hp i)
    (half_row_sum (half_length hN) _ _ i) ?_ htail
  let e := halfGap (half_length hN)
  let K := stiffness (weights k) 1 (state k u)
  have he : (e i).val = i.val := rfl
  have hrow (j) : K.submatrix e e i j =
      if j = i then (weights k (e i).castSucc:ℝ)*weights k (e i).succ else 0 := by
    rw [Matrix.submatrix_apply]
    unfold K
    rw [open_row hr hx hs (e i) (by omega) (by omega)]
    simp only [show e j = e i ↔ j = i from (halfGap_injective _).eq_iff]
  intro j hj
  change operator (K.submatrix e e) _ i j = 0
  rw [operator_ordinary _ i hrow]
  split_ifs <;> first | rfl | omega

theorem strict_step (hk : 0 < k) (hr : r < k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (hN : N+1 = middle k) (f g : Fin (N+1))
    (hf : f.val = 7+2*pads k+4*r) (hg : g.val = f.val+1)
    (hmat : stiffness (weights k) 1 (state k (u+s)) = stiffness (weights k) 1 (state k u) ∧
      mobility (weights k) 1 (state k (u+s)) = mobility (weights k) 1 (state k u))
    (hlo : 0 ≤ leftPressure hN u s f)
    (htail : ∀ i, g ≤ i → (q:ℝ) < leftPressure hN u s i) :
    ∀ i, g ≤ i → (q:ℝ) < leftPressure hN u (s+1) i := by
  intro i hi
  have hi' : i ≠ 0 := by
    intro he
    have hval : i.val = 0 := by rw [he, Fin.val_zero]
    omega
  rw [leftPressure_step hk hr.le hx hs hN hmat i hi']
  rcases hi.eq_or_lt with he | he
  · subst i
    have ht := open_total hk hr hx hs hN f g hf hg hmat.1 hlo (htail g le_rfl)
    exact strict_right hr hx hs hN _ f g hf hg ht htail
  · exact strict_beyond hk hr hx hs hN _ f g hf hg htail i he

theorem strict_one (hk : 0 < k) (hr : r < k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (hN : N+1 = middle k) (f g : Fin (N+1))
    (hf : f.val = 7+2*pads k+4*r) (hg : g.val = f.val+1)
    (hstart : ∀ i, g ≤ i → (q:ℝ) < leftPressure hN u 0 i) :
    ∀ i, g ≤ i → (q:ℝ) < leftPressure hN u 1 i := by
  refine strict_step (s := 0) hk hr hx hs hN f g hf hg ⟨rfl,rfl⟩ ?_ hstart
  rw [leftPressure, pressure_zero]
  exact stress_nonneg _ hx _

theorem strict_stage (hk : 0 < k) (hr : r < k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (hN : N+1 = middle k) (hst : Stable k u t)
    (f g : Fin (N+1)) (hf : f.val = 7+2*pads k+4*r) (hg : g.val = f.val+1)
    (hstart : ∀ i, g ≤ i → (q:ℝ) < leftPressure hN u 0 i) :
    ∀ i, g ≤ i → (q:ℝ) < leftPressure hN u t i := by
  have hall (s : ℕ) (h : s ≤ t) : ∀ i, g ≤ i → (q:ℝ) < leftPressure hN u s i := by
    induction s with
    | zero => exact hstart
    | succ s ih =>
      refine strict_step hk hr hx hs hN f g hf hg (hst.fixed s h) ?_ (ih (by omega))
      have he : stiffness (weights k) 1 (evolve (weights k) 1 (state k u) s) =
          stiffness (weights k) 1 (state k u) := by rw [restart_state]; exact (hst.fixed s h).1
      rw [leftPressure, oldPressure, predicted_true he, restart_state]
      exact (floor_nonneg hk).trans (hst.lower s h _)
  exact hall t le_rfl

#print axioms strict_step
#print axioms strict_one
#print axioms strict_stage

/-- No later designated pair can first come within range on the final
tentative round of this stage. No geometry at the new state is assumed. -/
theorem strict_excludes_later (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (hN : N+1 = middle k) (f g : Fin (N+1))
    (hf : f.val = 7+2*pads k+4*r) (hg : g.val = f.val+1)
    (htail : ∀ i, g ≤ i → (q:ℝ) < leftPressure hN u t i)
    (j : ℕ) (hj : r < j) (hj' : j < k) : ¬ contact k j (u+t) := by
  rintro ⟨a,b,ha,hb,hheard⟩
  have hm : middle k = 8+2*pads k+4*k := rfl
  let l : Fin (N+1) := ⟨a.val, by omega⟩
  let z : Fin (N+1) := ⟨a.val+1, by omega⟩
  have hl : l.val = a.val := rfl
  have hz : z.val = l.val+1 := rfl
  have he := open_pressure hj.le hj' hx hs hN l z ha hz t
  have he₁ := he l (Or.inl rfl)
  have he₂ := he z (Or.inr rfl)
  have hspan : leftGap hN (u+t) l + leftGap hN (u+t) z ≤ 1 := by
    rw [span_gaps hN l z hz, show (halfGap (half_length hN) l).castSucc = a from Fin.ext rfl,
      show (halfGap (half_length hN) z).succ = b from Fin.ext hb.symm]
    exact (le_abs_self _).trans (Finset.mem_filter.mp hheard).2
  have hp := (unopened_span (by norm_num [q] : 0 < (q:ℝ)) he₁ he₂).mp hspan
  linarith only [hp, htail l (by omega), htail z (by omega)]

#print axioms strict_excludes_later

end HK.Wire.Plan
