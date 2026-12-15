import Challenge
import Blocks
import PlanMix
import PlanReset

/-! The first unopened section in the left half. No contact in the
permitted list can touch the three sites defining its pair of gaps. -/

namespace HK.Wire.Plan

variable {N k r u : ℕ} {x : Fin (size k) → ℝ}

theorem open_site_masses (hr : r < k) (a b z y : Fin (size k))
    (ha : a.val = 7+2*pads k+4*r) (hb : b.val = a.val+1)
    (hz : z.val = b.val+1) (hy : y.val = z.val+1) :
    weights k a = 1 ∧ weights k b = c ∧ weights k z = 1 ∧ weights k y = d := by
  have hm : middle k = 8+2*pads k+4*k := rfl
  unfold weights
  rw [min_eq_left (show a.val ≤ 2*middle k-a.val by omega),
    min_eq_left (show b.val ≤ 2*middle k-b.val by omega),
    min_eq_left (show z.val ≤ 2*middle k-z.val by omega),
    min_eq_left (show y.val ≤ 2*middle k-y.val by omega)]
  refine ⟨?_,?_,?_,?_⟩ <;> unfold leftMass <;> split_ifs <;> first | rfl | omega

theorem open_site_contacts (hr : r < k) (hx : UnitGeometry x) (hs : OnlySkips k r x)
    (a b z : Fin (size k)) (hb : b.val = a.val+1) (hz : z.val = b.val+1)
    (hl : 7+2*pads k+4*r ≤ b.val) (hu : b.val ≤ middle k) :
    heard 1 x b = {a,b,z} := by
  have hm : middle k = 8+2*pads k+4*k := rfl
  ext j
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hj
    rcases (hx.heard_iff b j).mp hj with h | ⟨h | h, hd⟩
    · simp only [Fin.ext_iff]
      omega
    · obtain ⟨i, hi, he⟩ := hs b j h hj
      omega
    · have hr' : b ∈ heard 1 x j := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (abs_sub_comm _ _).le.trans hd⟩
      obtain ⟨i, hi, he⟩ := hs j b h hr'
      omega
  · rintro (rfl|rfl|rfl) <;> exact (hx.heard_iff _ _).mpr (Or.inl (by omega))

private theorem heard_mass_three (a b z : Fin (size k)) (hb : b.val = a.val+1)
    (hz : z.val = b.val+1) (hh : heard 1 x b = {a,b,z}) :
    mobility (weights k) 1 x b =
      1/((weights k b:ℝ)*((weights k a:ℝ) + weights k b + weights k z)) := by
  simp [mobility, hh, show a ≠ b by omega, show a ≠ z by omega, show b ≠ z by omega,
    add_assoc, one_div]

theorem open_site_mobility (hr : r < k) (hx : UnitGeometry x) (hs : OnlySkips k r x)
    (a b z y : Fin (size k)) (ha : a.val = 7+2*pads k+4*r)
    (hb : b.val = a.val+1) (hz : z.val = b.val+1) (hy : y.val = z.val+1) :
    mobility (weights k) 1 x b = 1/((c:ℝ)*((c:ℝ)+2)) ∧
      mobility (weights k) 1 x z = 1/((c:ℝ)+d+1) := by
  have hm : middle k = 8+2*pads k+4*k := rfl
  obtain ⟨ha',hb',hz',hy'⟩ := open_site_masses hr a b z y ha hb hz hy
  have hb₀ := open_site_contacts hr hx hs a b z hb hz (by omega) (by omega)
  have hz₀ := open_site_contacts hr hx hs b z y hz hy (by omega) (by omega)
  rw [heard_mass_three a b z hb hz hb₀, heard_mass_three b z y hz hy hz₀, ha', hb', hz', hy']
  norm_num [c, d]

#print axioms open_site_masses
#print axioms open_site_contacts
#print axioms open_site_mobility

/-- All remaining gaps on the left have a diagonal stiffness row in
the current graph. The sum here is over the full chain. -/
theorem open_row (_hr : r < k) (hx : UnitGeometry x) (hs : OnlySkips k r x)
    (a : Fin (2*middle k)) (ha : 7+2*pads k+4*r ≤ a.val) (hu : a.val < middle k)
    (j : Fin (2*middle k)) :
    stiffness (weights k) 1 x a j =
      if j = a then (weights k a.castSucc:ℝ) * weights k a.succ else 0 := by
  apply unpaired_stiffness hx hs
  intro i hi t ht hlo hhi
  have hm : middle k = 8+2*pads k+4*k := rfl
  omega

/-- The diagonal products at every still unopened pair equal c. -/
theorem open_pair_rows {s : ℕ} (hr : r ≤ s) (hsk : s < k) (hx : UnitGeometry x)
    (hs : OnlySkips k r x) (hN : N+1 = middle k) (f g : Fin (N+1))
    (hf : f.val = 7+2*pads k+4*s) (hg : g.val = f.val+1) :
    ∀ i, i = f ∨ i = g → ∀ j,
      stiffness (weights k) 1 x (halfGap (half_length hN) i) j =
        if j = halfGap (half_length hN) i then (c:ℝ) else 0 := by
  let e := halfGap (half_length hN)
  have hm : middle k = 8+2*pads k+4*k := rfl
  let y : Fin (size k) := ⟨g.val+2, by unfold size; omega⟩
  have hmid : (e g).castSucc = (e f).succ := Fin.ext hg
  obtain ⟨ha, hb, hz, _⟩ := open_site_masses hsk (e f).castSucc (e f).succ (e g).succ y
    hf rfl (show g.val+1 = f.val+1+1 by omega) rfl
  intro i hi j
  have hi' : (e i).val = i.val := rfl
  change stiffness _ _ _ (e i) j = if j = e i then _ else _
  rw [open_row (hr.trans_lt hsk) hx hs (e i) (by omega) (by omega)]
  rcases hi with rfl | rfl
  · rw [ha, hb, Nat.cast_one, one_mul]
  · rw [hmid, hb, hz, Nat.cast_one, mul_one]

theorem open_pressure {s : ℕ} (hr : r ≤ s) (hsk : s < k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u))
    (hN : N+1 = middle k) (f g : Fin (N+1))
    (hf : f.val = 7+2*pads k+4*s) (hg : g.val = f.val+1) (t : ℕ) (i : Fin (N+1))
    (hi : i = f ∨ i = g) :
    leftPressure hN u t i = 2*(q:ℝ)*leftGap hN (u+t) i := by
  rw [leftPressure, oldPressure, predicted, restart_state, leftGap]
  simp only [open_pair_rows hr hsk hx hs hN f g hf hg i hi, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, show (c:ℝ) = 2*(q:ℝ) by norm_num [c,q]]

#print axioms open_row
#print axioms open_pair_rows
#print axioms open_pressure

theorem span_gaps (hN : N+1 = middle k) (f g : Fin (N+1)) (hg : g.val = f.val+1) :
    leftGap hN u f + leftGap hN u g =
      state k u (halfGap (half_length hN) g).succ -
      state k u (halfGap (half_length hN) f).castSucc := by
  have he : (halfGap (half_length hN) f).succ =
      (halfGap (half_length hN) g).castSucc := Fin.ext hg.symm
  unfold leftGap gaps
  rw [he]
  ring

/-- An actual two-step contact contributes positively to the coupling
of the two cuts, even if the rest of the graph is unknown. -/
theorem skip_positive {n : ℕ} {w : Fin (n+1) → ℕ} {y : Fin (n+1) → ℝ}
    (hw : ∀ i, 0 < w i) (a b : Fin n) (hb : b.val = a.val+1)
    (h : b.succ ∈ heard 1 y a.castSucc) : 0 < stiffness w 1 y a b := by
  let p := fun i j => link w 1 y i j * spans i j a * spans i j b
  have hn (i j) : 0 ≤ p i j := by
    unfold p link spans
    split_ifs <;> positivity
  have ha : a.castSucc.val = a.val := rfl
  have hc : b.succ.val = b.val+1 := rfl
  have hp : 0 < p a.castSucc b.succ := by
    unfold p link spans
    rw [if_pos (Finset.mem_filter.mp h).2, if_pos (by omega), if_pos (by omega)]
    exact mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (hw _))
      (Nat.cast_pos.mpr (hw _))) one_pos) one_pos
  have h₁ := Finset.single_le_sum (f := p a.castSucc) (fun j _ => hn _ j)
    (Finset.mem_univ b.succ)
  have h₂ := Finset.single_le_sum (f := fun i => ∑ j, p i j)
    (fun i _ => Finset.sum_nonneg fun j _ => hn i j) (Finset.mem_univ a.castSucc)
  exact hp.trans_le (h₁.trans h₂)

/-- The first unopened pair remains open at every state using the
original stiffness. Nonnegative pressure fixes the sign of its span. -/
theorem open_total {s : ℕ} (hk : 0 < k) (hr : r < k)
    (hx : UnitGeometry (state k u)) (hs : OnlySkips k r (state k u))
    (hN : N+1 = middle k) (f g : Fin (N+1))
    (hf : f.val = 7+2*pads k+4*r) (hg : g.val = f.val+1)
    (he : stiffness (weights k) 1 (state k (u+s)) = stiffness (weights k) 1 (state k u))
    (hlo : 0 ≤ leftPressure hN u s f) (hright : (q:ℝ) < leftPressure hN u s g) :
    2*(q:ℝ) < leftPressure hN u s f + leftPressure hN u s g := by
  let e := halfGap (half_length hN)
  have hn : (e g).succ ∉ heard 1 (state k (u+s)) (e f).castSucc := by
    intro h
    have hp := skip_positive (weights_pos hk) (e f) (e g) hg h
    have hz := open_pair_rows le_rfl hr hx hs hN f g hf hg f (Or.inl rfl) (e g)
    have hne : e g ≠ e f := fun h => (show g ≠ f by omega) (halfGap_injective _ h)
    rw [he, hz, if_neg hne] at hp
    exact lt_irrefl _ hp
  have hfar : 1 < |state k (u+s) (e g).succ - state k (u+s) (e f).castSucc| :=
    lt_of_not_ge (fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hq : 0 < (q:ℝ) := by norm_num [q]
  have hF := open_pressure le_rfl hr hx hs hN f g hf hg s f (Or.inl rfl)
  have hG := open_pressure le_rfl hr hx hs hN f g hf hg s g (Or.inr rfl)
  have hpos : 0 < leftGap hN (u+s) f + leftGap hN (u+s) g :=
    pos_of_mul_pos_right (by linarith only [hF, hG, hlo, hright, hq])
      (by positivity : 0 ≤ 2*(q:ℝ))
  rw [← span_gaps hN f g hg, abs_of_pos hpos] at hfar
  exact lt_of_not_ge (fun h => hfar.not_le ((unopened_span hq hF hG).mpr h))

#print axioms span_gaps
#print axioms skip_positive
#print axioms open_total

end HK.Wire.Plan
