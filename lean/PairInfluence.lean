import Challenge
import Blocks
import PlanMix

/-! How much of an input supported on the two switched gaps reaches
each row of the reflecting pressure operator in one update. -/

namespace HK.Wire.Plan

variable {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {v : Fin (n+1) → ℝ} {f g : Fin n}

private theorem empty_column_entry (v : Fin (n+1) → ℝ) (i a : Fin n)
    (hne : i ≠ a) (hK : ∀ j, j.val ≤ a.val+1 → a.val ≤ j.val+1 → K i j = 0) :
    operator K v i a = 0 := by
  rw [operator, Matrix.sub_apply, Matrix.one_apply, if_neg hne, Matrix.mul_apply,
    zero_sub, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val ≤ a.val+1 ∧ a.val ≤ j.val+1
  · rw [hK j hj.1 hj.2, zero_mul]
  · rw [laplace_far v j a (by omega), mul_zero]

/-- The two rows in the pair and the two adjacent ordinary rows all give
the pair total weight `d/(c+d+2)`. No other row receives any contribution. -/
theorem PairRows.influence (p : PairRows K v f g) (hsym : ∀ i j, K i j = K j i)
    (hborder : ∀ i : Fin n, i.val+1 = f.val ∨ i.val = g.val+1 →
      ∀ j, K i j = if j = i then (d:ℝ) else 0)
    (i : Fin n) :
    operator K v i f + operator K v i g =
      if i.val ≤ g.val+1 ∧ f.val ≤ i.val+1 then (d:ℝ)/((c:ℝ)+d+2) else 0 := by
  have hfg := p.next
  have hc : 0 < (c:ℝ) := by norm_num [c]
  have hd : 0 < (d:ℝ) := by norm_num [d]
  by_cases hi : i = f
  · subst i
    have hr := operator_pair_left f g hfg hc hd p.left p.vL p.vM p.vR
    rw [hr,hr]
    split_ifs <;> first | omega | norm_num [c,d]
  by_cases hi' : i = g
  · subst i
    have hr := operator_pair_right f g hfg hc hd p.right p.vL p.vM p.vR
    rw [hr,hr]
    split_ifs <;> first | omega | norm_num [c,d]
  by_cases hl : i.val+1 = f.val
  · have hr := operator_ordinary v i (hborder i (.inl hl))
    rw [hr,hr, show i.succ = f.castSucc from Fin.ext hl, p.vL]
    split_ifs <;> first | omega | norm_num [c,d]
  by_cases hu : i.val = g.val+1
  · have hr := operator_ordinary v i (hborder i (.inr hu))
    rw [hr,hr, show i.castSucc = g.succ from Fin.ext hu, p.vR]
    split_ifs <;> first | omega | norm_num [c,d]
  have hz (j : Fin n) (hj : j.val ≤ g.val+1) (hj' : f.val ≤ j.val+1) : K i j = 0 := by
    rw [hsym]
    rcases show j = f ∨ j = g ∨ (j.val+1 = f.val ∨ j.val = g.val+1) by omega with h|h|h
    · rw [h, p.left, if_neg hi, if_neg hi']
    · rw [h, p.right, if_neg hi, if_neg hi']
    · rw [hborder j h, if_neg (by omega : i ≠ j)]
  rw [empty_column_entry v i f hi (fun j hj hj' => hz j (by omega) hj'),
    empty_column_entry v i g hi' (fun j hj hj' => hz j hj (by omega)), add_zero,
    if_neg (by omega : ¬ (i.val ≤ g.val+1 ∧ f.val ≤ i.val+1))]

variable {k r N : ℕ} {x : Fin (size k) → ℝ}

theorem BlockSites.border {a b : Fin (2*middle k)} (p : BlockSites k x a b)
    (hx : UnitGeometry x) (hs : OnlySkips k r x)
    (i : Fin (2*middle k)) (hi : i.val+1 = a.val ∨ i.val = b.val+1)
    (j : Fin (2*middle k)) : stiffness (weights k) 1 x i j =
      if j = i then (d:ℝ) else 0 := by
  have hab := p.next
  have hleft : a.castSucc.val = a.val := rfl
  have hright : b.succ.val = a.val+2 := by rw [Fin.val_succ,hab]
  have hres := hs.residue a.castSucc b.succ hright p.hit
  have hf : ∀ u, u < r → ∀ t : ℕ,
      t = 7+2*pads k+4*u ∨ t+2+(7+2*pads k+4*u) = 2*middle k →
      t ≤ i.val → i.val ≤ t+1 → False := by
    unfold middle
    intros
    omega
  rw [unpaired_stiffness hx hs i hf]
  rcases hi with h|h
  · rw [p.before i.castSucc h, show i.succ = a.castSucc from Fin.ext h, p.wL,
      Nat.cast_one, mul_one]
  · rw [show i.castSucc = b.succ from Fin.ext h, p.wR,
      p.after i.succ (by rw [Fin.val_succ,h]), Nat.cast_one, one_mul]

/-- The half-chain influence bound comes from the actual skip edge,
including all tests on adjacent ordinary gaps. -/
theorem half_influence (hk : 0 < k) (hr : r ≤ k) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) (hN : N+1 = middle k)
    (a b : Fin (N+1)) (hab : b.val = a.val+1)
    (hn : skipWeight (weights k) 1 x (halfGap (half_length hN) a) ≠ 0)
    (i : Fin (N+1)) :
    let P := halfOperator (half_length hN) (stiffness (weights k) 1 x)
      (mobility (weights k) 1 x)
    P i a + P i b ≤ 1/2 := by
  let e := halfGap (half_length hN)
  have he (j) : (e j).val = j.val := rfl
  have hp := block_sites hk hr hs (g := e b) (show (e b).val = (e a).val+1 from hab) hn
  have hb := hp.side
  rw [he, he] at hb
  have hpair := PairRows.half (a := a) (b := b) (half_length hN) (hp.rows hx hs) (by omega)
  have hborder (z : Fin (N+1)) (hz : z.val+1 = a.val ∨ z.val = b.val+1)
      (j : Fin (N+1)) :
      stiffness (weights k) 1 x (e z) (e j) = if j = z then (d:ℝ) else 0 := by
    have heq : e j = e z ↔ j = z := (halfGap_injective _).eq_iff
    simpa only [heq] using hp.border hx hs (e z) hz (e j)
  have h := hpair.influence (fun z j => stiffness_symm (weights k) 1 x (e z) (e j))
    hborder i
  intro P
  exact h.le.trans (by split <;> norm_num [c,d])

#print axioms PairRows.influence
#print axioms BlockSites.border
#print axioms half_influence

end HK.Wire.Plan
