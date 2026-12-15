import Challenge
import Layout
import BlockSites
import WireWeights
import Half

/-! Classification of stiffness and mobility rows on the full chain and
its reflecting half, using the actual weighted listening graph. -/

namespace HK.Wire.Plan

variable {k r N : ℕ} {x : Fin (size k) → ℝ} {f g : Fin (2*middle k)}

theorem block_equal (hk : 0 < k) (hr : r ≤ k) (_hx : UnitGeometry x)
    (hs : OnlySkips k r x) (a b : Fin (2*middle k))
    (hab : b.val = a.val+1) (hn : skipWeight (weights k) 1 x a ≠ 0) :
    weights k a.castSucc = weights k b.succ := by
  have h := block_sites hk hr hs hab hn
  exact h.wL.trans h.wR.symm

theorem block_skip_le (hk : 0 < k) (hr : r ≤ k) (hs : OnlySkips k r x)
    (a : Fin (2*middle k)) : skipWeight (weights k) 1 x a ≤ 1 := by
  by_cases hn : skipWeight (weights k) 1 x a = 0
  · exact hn.le.trans zero_le_one
  by_cases he : a.val+1 < 2*middle k
  · let b : Fin (2*middle k) := ⟨a.val+1,he⟩
    exact (block_sites hk hr hs (g := b) rfl hn).unit.le
  · exact False.elim (hn (dif_neg he))

private theorem block_diagonal {n : ℕ} {w : Fin (n+1) → ℕ} {y : Fin (n+1) → ℝ}
    (hy : UnitGeometry y) (a b : Fin n) (hab : a ≠ b)
    (he : stiffness w 1 y a b = 1)
    (hw : (w a.castSucc:ℝ) * w a.succ = (c:ℝ)) :
    stiffness w 1 y a a = (c:ℝ)+1 := by
  rw [← stiffness_margin w hy.near hy.far, hw, Finset.sum_eq_single b]
  · rw [he]
  · intro j hj hjb
    exact stiffness_unique hy a b hab (he.trans_ne one_ne_zero) j (Finset.mem_erase.mp hj).1 hjb
  · exact fun h => (h (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩)).elim

/-- Every contact contributes a single `1` at each of the four positions
of the two-by-two block. Both ordinary diagonal products are `c`. -/
theorem BlockSites.rows (b : BlockSites k x f g) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) :
    PairRows (stiffness (weights k) 1 x) (mobility (weights k) 1 x) f g := by
  have hfg := b.next
  have hl := b.lo
  have hu := b.hi
  have hne : f ≠ g := by omega
  have hmid : g.castSucc = f.succ := Fin.ext hfg
  have he : stiffness (weights k) 1 x f g = 1 :=
    (stiffness_next (weights k) hx.near hx.far f g hfg).trans b.unit
  have he' := (stiffness_symm (weights k) 1 x g f).trans he
  have hff := block_diagonal hx f g hne he (by rw [b.wL, b.wM, Nat.cast_one, one_mul])
  have hgg := block_diagonal hx g f hne.symm he'
    (by rw [hmid, b.wM, b.wR, Nat.cast_one, mul_one])
  obtain ⟨hvL,hvM,hvR⟩ := b.mobilities hx hs
  refine ⟨hfg, by omega, by omega, ?_, ?_, hvL, hvM, hvR⟩
  · intro j
    split_ifs with hj hj'
    · exact hj.symm ▸ hff
    · exact hj'.symm ▸ he
    · exact stiffness_unique hx f g hne (he.trans_ne one_ne_zero) j hj hj'
  · intro j
    split_ifs with hj hj'
    · exact hj.symm ▸ he'
    · exact hj'.symm ▸ hgg
    · exact stiffness_unique hx g f hne.symm (he'.trans_ne one_ne_zero) j hj' hj

theorem block_rows (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) (hfg : g.val = f.val+1)
    (hn : skipWeight (weights k) 1 x f ≠ 0) :
    PairRows (stiffness (weights k) 1 x) (mobility (weights k) 1 x) f g :=
  (block_sites hk hr hs hfg hn).rows hx hs

theorem classify_sites (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) (i : Fin (2*middle k)) :
    (∀ j, stiffness (weights k) 1 x i j =
      if j = i then (weights k i.castSucc:ℝ) * weights k i.succ else 0) ∨
      (∃ g, BlockSites k x i g) ∨ ∃ f, BlockSites k x f i := by
  by_cases ha : ∃ j, i ≠ j ∧ stiffness (weights k) 1 x i j ≠ 0
  · obtain ⟨j,hij,hn⟩ := ha
    have hb := mt (stiffness_far_zero (weights k) hx.near hx.far i j) hn
    rcases lt_or_gt_of_ne hij with h | h
    · have he : j.val = i.val+1 := by omega
      rw [stiffness_next (weights k) hx.near hx.far i j he] at hn
      exact Or.inr (Or.inl ⟨j, block_sites hk hr hs he hn⟩)
    · have he : i.val = j.val+1 := by omega
      rw [stiffness_symm (weights k) 1 x i j,
        stiffness_next (weights k) hx.near hx.far j i he] at hn
      exact Or.inr (Or.inr ⟨j, block_sites hk hr hs he hn⟩)
  · have hz (j) (hj : j ≠ i) : stiffness (weights k) 1 x i j = 0 :=
      Classical.byContradiction fun hn => ha ⟨j, hj.symm, hn⟩
    left
    intro j
    split_ifs with hj
    · subst j
      rw [← stiffness_margin (weights k) hx.near hx.far,
        Finset.sum_eq_zero (fun a ha => hz a (Finset.mem_erase.mp ha).1), add_zero]
    · exact hz j hj

theorem classify_full (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) (i : Fin (2*middle k)) :
    let K := stiffness (weights k) 1 x
    let v := mobility (weights k) 1 x
    (∀ j, K i j = if j = i then (weights k i.castSucc:ℝ) * weights k i.succ else 0) ∨
      (∃ g, PairRows K v i g) ∨ ∃ f, PairRows K v f i := by
  rcases classify_sites hk hr hx hs i with h | ⟨g,b⟩ | ⟨f,b⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨g, b.rows hx hs⟩)
  · exact Or.inr (Or.inr ⟨f, b.rows hx hs⟩)

/-- The reflecting cut lies strictly between active pairs. -/
theorem block_closed (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) (hN : N+1 = middle k)
    (i : Fin (N+1)) (j : Fin (2*middle k)) (hj : j ∉ Set.range (halfGap (half_length hN))) :
    stiffness (weights k) 1 x (halfGap (half_length hN) i) j = 0 := by
  let e := halfGap (half_length hN)
  have hi : (e i).val < middle k := i.isLt.trans_le hN.le
  have hj' : middle k ≤ j.val := le_of_not_gt fun h =>
    hj ⟨⟨j.val, h.trans_le hN.ge⟩, Fin.ext rfl⟩
  by_contra hn
  have hb := mt (stiffness_far_zero (weights k) hx.near hx.far (e i) j) hn
  have he : j.val = (e i).val+1 := by omega
  change stiffness (weights k) 1 x (e i) j ≠ 0 at hn
  rw [stiffness_next (weights k) hx.near hx.far (e i) j he] at hn
  have hside := (block_sites hk hr hs he hn).side
  omega

theorem block_zero (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) (hN : N+1 = middle k)
    (i : Fin (N+1)) (hi : i ≠ 0) :
    stiffness (weights k) 1 x (halfGap (half_length hN) i) (halfGap (half_length hN) 0) = 0 := by
  let e := halfGap (half_length hN)
  have hz : (e 0).val = 0 := rfl
  have hne : e i ≠ e 0 := fun he => hi (halfGap_injective _ he)
  rw [stiffness_symm]
  rcases classify_full hk hr hx hs (e 0) with h | ⟨g,b⟩ | ⟨f,b⟩
  · exact (h (e i)).trans (if_neg hne)
  · have := b.lo
    omega
  · have := b.next
    omega

/-- Restricting a block strictly inside the half preserves all three
mobility values and both stiffness rows. -/
theorem PairRows.half {n l : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    {v : Fin (n+1) → ℝ} {a b : Fin l} (h : l ≤ n)
    (p : PairRows K v (halfGap h a) (halfGap h b)) (hhi : b.val+4 ≤ l) :
    PairRows (K.submatrix (halfGap h) (halfGap h)) (halfMobility h v) a b := by
  have hab : b.val = a.val+1 := p.next
  have hlo : 7 ≤ a.val := p.lo
  have he (i j : Fin l) : halfGap h i = halfGap h j ↔ i = j :=
    (halfGap_injective h).eq_iff
  refine ⟨hab, hlo, hhi, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    simp only [Matrix.submatrix_apply, p.left, he]
  · intro j
    simp only [Matrix.submatrix_apply, p.right, he]
  · have ha : a.castSucc.val = a.val := rfl
    rw [halfMobility_inside h v a.castSucc (by omega) (by omega)]
    exact p.vL
  · rw [halfMobility_inside h v a.succ (by simp) (by rw [Fin.val_succ]; omega)]
    exact p.vM
  · rw [halfMobility_inside h v b.succ (by simp) (by rw [Fin.val_succ]; omega)]
    exact p.vR

theorem classify_half (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) (hN : N+1 = middle k) (i : Fin (N+1)) :
    let e := halfGap (half_length hN)
    let K := (stiffness (weights k) 1 x).submatrix e e
    let v := halfMobility (half_length hN) (mobility (weights k) 1 x)
    (∀ j, K i j = if j = i then (weights k (e i).castSucc:ℝ) * weights k (e i).succ else 0) ∨
      (∃ g, PairRows K v i g) ∨ ∃ f, PairRows K v f i := by
  intro e K v
  have hi : (e i).val = i.val := rfl
  rcases classify_sites hk hr hx hs (e i) with h | ⟨g,b⟩ | ⟨f,b⟩
  · left
    intro j
    have he : e j = e i ↔ j = i := (halfGap_injective (half_length hN)).eq_iff
    simpa only [K, Matrix.submatrix_apply, he] using h (e j)
  · have hb := b.side
    let a : Fin (N+1) := ⟨g.val, by omega⟩
    have he : e a = g := Fin.ext rfl
    right
    left
    refine ⟨a, PairRows.half (half_length hN) ?_ ?_⟩
    · change PairRows _ _ (e i) (e a)
      rw [he]
      exact b.rows hx hs
    · change g.val+4 ≤ N+1
      omega
  · have hb := b.side
    have hfi := b.next
    let a : Fin (N+1) := ⟨f.val, by omega⟩
    have he : e a = f := Fin.ext rfl
    right
    right
    refine ⟨a, PairRows.half (half_length hN) ?_ (by omega)⟩
    change PairRows _ _ (e a) (e i)
    rw [he]
    exact b.rows hx hs

#print axioms block_equal
#print axioms block_skip_le
#print axioms BlockSites.rows
#print axioms block_rows
#print axioms classify_sites
#print axioms classify_full
#print axioms block_closed
#print axioms block_zero
#print axioms PairRows.half
#print axioms classify_half

end HK.Wire.Plan
