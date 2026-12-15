import Challenge
import LoadedClip
import Blocks
import Ordinary
import PlanMix

/-! Adjacent cumulative comparisons on the left half of the plan.
The rates below are bounded using the actual hearing sets. -/

noncomputable section
namespace HK.Wire.Plan

variable {k r N : ℕ} {x : Fin (size k) → ℝ}

private abbrev clipGap (hN : N+1 = middle k) := halfGap (half_length hN)

private abbrev clipK (hN : N+1 = middle k) (x : Fin (size k) → ℝ) :=
  (stiffness (weights k) 1 x).submatrix (clipGap hN) (clipGap hN)

private abbrev clipV (hN : N+1 = middle k) (x : Fin (size k) → ℝ) :=
  halfMobility (half_length hN) (mobility (weights k) 1 x)

private def singleRow (hN : N+1 = middle k) (x : Fin (size k) → ℝ)
    (i : Fin (N+1)) : Prop :=
  ∀ j, clipK hN x i j = if j = i then
    (weights k (clipGap hN i).castSucc:ℝ) * weights k (clipGap hN i).succ else 0

private theorem clip_speed (hN : N+1 = middle k) (i : Fin (N+1)) :
    clipV hN x i.succ ≤ mobility (weights k) 1 x (clipGap hN i).succ := by
  unfold clipV halfMobility
  split
  · exact mobility_nonneg _ _ _
  · exact le_rfl

private theorem clip_rate (hk : 0 < k) (hx : UnitGeometry x)
    (hN : N+1 = middle k) (i : Fin (N+1)) (z : Fin (size k))
    (hz : z.val = i.val+2) :
    let a := clipGap hN i
    clipV hN x i.succ ≤ 1/((weights k a.succ:ℝ)*
      ((weights k a.castSucc:ℝ) + weights k a.succ + weights k z)) := by
  intro a
  have hs := heard_three_lower (weights_pos hk) hx a.castSucc a.succ z rfl hz
  have hw (j) : 0 < (weights k j:ℝ) := Nat.cast_pos.mpr (weights_pos hk _)
  have hm := mul_le_mul_of_nonneg_left hs (hw a.succ).le
  refine (clip_speed hN i).trans ?_
  rw [mobility, ← one_div]
  exact one_div_le_one_div_of_le
    (mul_pos (hw _) (add_pos (add_pos (hw _) (hw _)) (hw _))) hm

private theorem clip_rate_last (hk : 0 < k) (hx : UnitGeometry x)
    (hN : N+1 = middle k) (i : Fin (N+1)) :
    let a := clipGap hN i
    clipV hN x i.succ ≤ 1/((weights k a.succ:ℝ)*
      ((weights k a.castSucc:ℝ) + weights k a.succ + 1)) := by
  intro a
  let z : Fin (size k) := ⟨i.val+2, by unfold size; omega⟩
  have h₁ : 1 ≤ (weights k z:ℝ) := by exact_mod_cast (weights_pos hk z : 1 ≤ _)
  have hw (j) : 0 < (weights k j:ℝ) := Nat.cast_pos.mpr (weights_pos hk _)
  refine (clip_rate hk hx hN i z rfl).trans ?_
  exact one_div_le_one_div_of_le (mul_pos (hw _) (add_pos (add_pos (hw _) (hw _)) one_pos))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) (hw _).le)

private theorem clip_block (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) {hN : N+1 = middle k} {f g : Fin (N+1)}
    (h : PairRows (clipK hN x) (clipV hN x) f g) :
    BlockSites k x (clipGap hN f) (clipGap hN g) := by
  have hfg := h.next
  refine block_sites hk hr hs hfg ?_
  rw [← stiffness_next (weights k) hx.near hx.far (clipGap hN f) (clipGap hN g) hfg]
  change clipK hN x f g ≠ 0
  rw [h.left, if_neg (show g ≠ f by omega), if_pos rfl]
  exact one_ne_zero

private theorem clip_ordinary (hk : 0 < k) (hx : UnitGeometry x)
    (hN : N+1 = middle k) (hp : ∀ i j, 0 ≤ operator (clipK hN x) (clipV hN x) i j)
    (i j : Fin (N+1)) (hij : j.val = i.val+1)
    (hi : singleRow hN x i) (hj : singleRow hN x j) :
    CumulativeOrder (operator (clipK hN x) (clipV hN x) i)
      (operator (clipK hN x) (clipV hN x) j) := by
  let a := clipGap hN i
  let b := clipGap hN j
  have hmid : b.castSucc = a.succ := Fin.ext hij
  have hw (t) : 0 < (weights k t:ℝ) := Nat.cast_pos.mpr (weights_pos hk _)
  have hlast := clip_rate_last hk hx hN j
  change clipV hN x j.succ ≤ 1/((weights k b.succ:ℝ)*
    ((weights k b.castSucc:ℝ) + weights k b.succ + 1)) at hlast
  rw [hmid] at hlast
  refine operator_cross_ordinary i j hij (hw a.castSucc) (hw a.succ) (hw b.succ)
    hi ?_ ?_ ?_ (hp i) (hp j) (half_row_sum (half_length hN) _ _ i)
  · intro l
    rw [← hmid]
    exact hj l
  · exact clip_rate hk hx hN i b.succ (by change j.val+1 = i.val+2; omega)
  · refine hlast.trans (one_div_le_one_div_of_le ?_ ?_)
    · exact mul_pos (hw _) (add_pos (hw _) (hw _))
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (hw _).le

private theorem clip_before (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) (hN : N+1 = middle k)
    (hp : ∀ i j, 0 ≤ operator (clipK hN x) (clipV hN x) i j)
    (i f g : Fin (N+1)) (hif : f.val = i.val+1)
    (hi : singleRow hN x i) (h : PairRows (clipK hN x) (clipV hN x) f g) :
    CumulativeOrder (operator (clipK hN x) (clipV hN x) i)
      (operator (clipK hN x) (clipV hN x) f) := by
  have b := clip_block hk hr hx hs h
  have hl := b.before (clipGap hN i).castSucc hif.symm
  have hm : (clipGap hN i).succ = (clipGap hN f).castSucc := Fin.ext hif.symm
  refine operator_cross_before i f g hif h.next
    (by norm_num [c] : 0 < (c:ℝ)) (by norm_num [d] : 0 < (d:ℝ)) ?_
    h.left h.vL h.vM h.vR (hp i) (hp f) (half_row_sum (half_length hN) _ _ i)
  intro j
  rw [hi j, hl, hm, b.wL, Nat.cast_one, mul_one]

private theorem clip_after (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) (hN : N+1 = middle k)
    (hp : ∀ i j, 0 ≤ operator (clipK hN x) (clipV hN x) i j)
    (f g j : Fin (N+1)) (hgj : j.val = g.val+1)
    (h : PairRows (clipK hN x) (clipV hN x) f g) (hj : singleRow hN x j) :
    CumulativeOrder (operator (clipK hN x) (clipV hN x) g)
      (operator (clipK hN x) (clipV hN x) j) := by
  have b := clip_block hk hr hx hs h
  have hu := b.after (clipGap hN j).succ (by change j.val+1 = g.val+2; omega)
  have hm : (clipGap hN j).castSucc = (clipGap hN g).succ := Fin.ext hgj
  refine operator_cross_after f g j h.next hgj
    (by norm_num [c] : 0 < (c:ℝ)) (by norm_num [d] : 0 < (d:ℝ)) h.right ?_
    h.vL h.vM h.vR ?_ (hp g) (hp j) (half_row_sum (half_length hN) _ _ g)
  · intro t
    rw [hj t, hu, hm, b.wR, Nat.cast_one, one_mul]
  · have hr' := clip_rate_last hk hx hN j
    dsimp only at hr'
    rw [hu, hm, b.wR, Nat.cast_one, show (1:ℝ)+d+1 = d+2 by ring] at hr'
    exact hr'

private theorem clip_pattern (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) (hN : N+1 = middle k)
    (hp : ∀ i j, 0 ≤ operator (clipK hN x) (clipV hN x) i j)
    (ht : ∀ i, singleRow hN x i ∨ (∃ g, PairRows (clipK hN x) (clipV hN x) i g) ∨
      ∃ f, PairRows (clipK hN x) (clipV hN x) f i)
    (i j : Fin (N+1)) (hij : j.val = i.val+1) :
    CumulativeOrder (operator (clipK hN x) (clipV hN x) i)
      (operator (clipK hN x) (clipV hN x) j) := by
  have hpairs (p : PairRows (clipK hN x) (clipV hN x) i j) :
      CumulativeOrder (operator (clipK hN x) (clipV hN x) i)
        (operator (clipK hN x) (clipV hN x) j) :=
    operator_cross_pair i j hij (by norm_num [c] : 0 < (c:ℝ)) (by norm_num [d] : 0 < (d:ℝ))
      p.left p.right p.vL p.vM p.vR (hp j) (half_row_sum (half_length hN) _ _ i)
      (half_row_sum (half_length hN) _ _ j)
  have hright (f : Fin (N+1)) (p : PairRows (clipK hN x) (clipV hN x) f j) :
      CumulativeOrder (operator (clipK hN x) (clipV hN x) i)
        (operator (clipK hN x) (clipV hN x) j) := by
    have hnext := p.next
    have he : f = i := by omega
    subst f
    exact hpairs p
  rcases ht i with hi | ⟨g,p⟩ | ⟨f,p⟩
  · rcases ht j with hj | ⟨g,p⟩ | ⟨f,p⟩
    · exact clip_ordinary hk hx hN hp i j hij hi hj
    · exact clip_before hk hr hx hs hN hp i j g hij hi p
    · exact hright f p
  · have he : g = j := Fin.ext (p.next.trans hij.symm)
    subst g
    exact hpairs p
  · rcases ht j with hj | ⟨g,p'⟩ | ⟨f',p'⟩
    · exact clip_after hk hr hx hs hN hp f i j hij p hj
    · have hf := p.next
      have hg := p'.next
      have b := clip_block hk hr hx hs p
      have b' := clip_block hk hr hx hs p'
      have hf' : f.val % 4 = (7+2*pads k) % 4 :=
        hs.residue _ _ (show i.val+1 = f.val+2 by omega) b.hit
      have hj' : j.val % 4 = (7+2*pads k) % 4 :=
        hs.residue _ _ (show g.val+1 = j.val+2 by omega) b'.hit
      omega
    · exact hright f' p'

/-- The actual reflecting operator satisfies the required cumulative
inequalities for every pair of consecutive rows. -/
theorem half_cumulative (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) (hN : N+1 = middle k)
    (hp : ∀ i j, 0 ≤ halfOperator (half_length hN)
      (stiffness (weights k) 1 x) (mobility (weights k) 1 x) i j)
    (i j : Fin (N+1)) (hij : j.val = i.val+1) :
    let P := halfOperator (half_length hN) (stiffness (weights k) 1 x)
      (mobility (weights k) 1 x)
    CumulativeOrder (P i) (P j) :=
  clip_pattern hk hr hx hs hN hp (classify_half hk hr hx hs hN) i j hij

#print axioms half_cumulative

variable {u t : ℕ}

/-- A tentative update preserves order below the threshold, even if
the next graph differs. The centre is fixed by reflection. -/
theorem clip_one (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (hN : N+1 = middle k)
    (hp : ∀ i j, 0 ≤ leftTransition hN u i j)
    (hclip : Monotone fun i =>
      min (stress (weights k) 1 (state k u) (halfGap (half_length hN) i) - (q:ℝ)) 0) :
    Monotone fun i => min (leftPressure hN u 1 i - (q:ℝ)) 0 := by
  have hz : siteMean (weights k) 1 (state k u) (halfEnd (half_length hN)) -
      state k u (halfEnd (half_length hN)) = 0 := by
    rw [show halfEnd (half_length hN) = centre k from Fin.ext hN]
    exact centre_velocity hk zero_lt_one u
  exact tentative_clipped (half_length hN) q (weights_pos hk) hx rfl rfl
    (block_closed hk hr hx hs hN) (block_zero hk hr hx hs hN) hz hp
    (half_cumulative hk hr hx hs hN hp) hclip

#print axioms clip_one

/-- Iterate a single pair of cumulative comparisons over a fixed stage.
Only the profiles strictly before time t must have the original graph.
The result at t refers to tentative pressures using that graph. -/
theorem clip_stage (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry (state k u))
    (hs : OnlySkips k r (state k u)) (hN : N+1 = middle k) (hst : Stable k u t)
    (hclip : Monotone fun i => min (leftPressure hN u 0 i - (q:ℝ)) 0) :
    Monotone fun i => min (leftPressure hN u t i - (q:ℝ)) 0 := by
  have hp := (mix_plan hk hr hx hs hN (classify_full hk hr hx hs)
    (classify_half hk hr hx hs hN)).positive
  have hc := half_cumulative hk hr hx hs hN hp
  have hclosed := block_closed hk hr hx hs hN
  have hload := block_zero hk hr hx hs hN
  have all (s : ℕ) (hs' : s ≤ t) :
      Monotone fun i => min (leftPressure hN u s i - (q:ℝ)) 0 := by
    induction s with
    | zero => exact hclip
    | succ s ih =>
      have hm := ih (by omega)
      let e := halfGap (half_length hN)
      let K := stiffness (weights k) 1 (state k u)
      let v := mobility (weights k) 1 (state k u)
      let y := evolve (weights k) 1 (state k u) s
      have he : stiffness (weights k) 1 y = K := by
        unfold y
        rw [restart_state]
        exact (hst.fixed s hs').1
      have hv : mobility (weights k) 1 y = v := by
        unfold y
        rw [restart_state]
        exact (hst.fixed s hs').2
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
      have hstep (i : Fin (N+1)) :
          leftPressure hN u (s+1) i =
            (∑ j, leftTransition hN u i j * leftPressure hN u s j) -
            K (e i) (e 0) * (v 0 * oldPressure k u s (e 0)) := by
        exact (predicted_step (weights_pos hk) zero_lt_one (x := state k u) (s := s)
          he hv (e i)).trans (half_operator_eq (half_length hN) _ hclosed hz' i)
      refine loaded_clipped (leftTransition hN u) q (leftPressure hN u s)
        (leftPressure hN u (s+1)) hp (half_row_sum (half_length hN) K v) hc hm ?_ ?_
      · rw [hstep]
        apply sub_le_self
        have hfloor : 0 ≤ oldPressure k u s (e 0) := by
          rw [hf]
          unfold y
          rw [restart_state]
          exact (floor_nonneg hk).trans (hst.lower s hs' _)
        exact mul_nonneg (stiffness_nonneg _ _ _ _ _)
          (mul_nonneg (mobility_nonneg _ _ _) hfloor)
      · intro i hi
        have hz₀ : K (e i) (e 0) = 0 := hload i hi
        rw [hstep, hz₀, zero_mul, sub_zero]
  exact all t le_rfl

#print axioms clip_stage

end HK.Wire.Plan
end
