import Challenge
import PlanActivation
import OpenSites

/-! Numerical gap intervals for the tentative profile. A gap shorter
than 0.64 away from the crowd must either be in the transition at index
two or five, or belong to a designated switching pair. -/

namespace HK.Wire.Plan

variable {k r u N : ℕ} {hN : N+1 = middle k}

/-- Hypotheses for a geometric update from the old graph. -/
structure GeometryInput (hN : N+1 = middle k) (r u : ℕ) : Prop where
  rank : r < k
  geometry : UnitGeometry (state k u)
  skips : OnlySkips k r (state k u)
  lower : ∀ i, floorPressure k ≤ leftPressure hN u 1 i
  upper : ∀ i, leftPressure hN u 1 i ≤ (q:ℝ)+3/5
  edge : ∀ i : Fin (N+1), i.val = 1 → leftGap hN (u+1) i ≤ 1
  strict : ∀ i : Fin (N+1), 8+2*pads k+4*r ≤ i.val → (q:ℝ) < leftPressure hN u 1 i

def Narrow (k i : ℕ) : Prop :=
  i = 2 ∨ i = 5 ∨ ∃ j < k, i = 7+2*pads k+4*j ∨ i = 8+2*pads k+4*j

/-- Numerical bounds chosen so that a wide gap and any gap beyond
the endpoint crowd have combined length strictly greater than one. -/
structure GapBand (k i : ℕ) (z : ℝ) : Prop where
  adjacent : 0 < z ∧ z ≤ 1
  first : i = 0 → ((q:ℝ)/2)/(crowd k:ℝ) < z
  second : i = 1 → 1-((q:ℝ)/2)/(crowd k:ℝ) ≤ z
  short : i ≠ 0 → 39/100 ≤ z
  wide : i ≠ 0 → ¬ Narrow k i → 64/100 ≤ z

private theorem tail_wide (k i : ℕ) (hi : 7 ≤ i) (hn : ¬ Narrow k i) :
    leftMass k i * leftMass k (i+1) = d := by
  have hm : middle k = 8+2*pads k+4*k := rfl
  have ha (a : ℕ) (he : a = i ∨ a = i+1) :
      leftMass k a = if a % 2 = 1 then 1 else d := by
    have hx : ¬ (8+2*pads k ≤ a ∧ a < middle k ∧ (a - (8+2*pads k)) % 4 = 0) := by
      intro h
      exact hn (.inr (.inr ⟨(a - (8+2*pads k))/4, by omega, by omega⟩))
    unfold leftMass
    split_ifs <;> first | rfl | omega
  rw [ha i (.inl rfl), ha (i+1) (.inr rfl)]
  split_ifs <;> omega

private theorem gap_product (k i : ℕ) (hi : 2 ≤ i) :
    1250000000000 ≤ (↑(leftMass k i * leftMass k (i+1)):ℝ) ∧
    (↑(leftMass k i * leftMass k (i+1)):ℝ) ≤ 2500000000000 ∧
    (¬ Narrow k i → (↑(leftMass k i * leftMass k (i+1)):ℝ) ≤ 1500000000000) := by
  by_cases h : 7 ≤ i
  · refine ⟨?_,?_,fun hn => ?_⟩
    · rcases tail_product k i h with e | e <;> rw [e] <;> norm_num [c,d]
    · rcases tail_product k i h with e | e <;> rw [e] <;> norm_num [c,d]
    · rw [tail_wide k i h hn]
      norm_num [d]
  obtain ⟨_, _, h₂, h₃, h₄, h₅, h₆⟩ := prefix_products k
  have he : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [h₂, h₃, h₄, h₅, h₆, c, d, Narrow]

/-- Evaluate a singleton stiffness row on the new gaps. -/
theorem ordinary_pressure {a : Fin (N+1)}
    (hrow : ∀ j, stiffness (weights k) 1 (state k u) (halfGap (half_length hN) a) j =
      if j = halfGap (half_length hN) a then
        (weights k (halfGap (half_length hN) a).castSucc:ℝ) *
          weights k (halfGap (half_length hN) a).succ else 0) (t : ℕ) :
    leftPressure hN u t a = (↑(leftMass k a.val * leftMass k (a.val+1)):ℝ) *
      leftGap hN (u+t) a := by
  have hl : (halfGap (half_length hN) a).castSucc.val = a.val := rfl
  have hr : (halfGap (half_length hN) a).succ.val = a.val+1 := rfl
  rw [leftPressure, oldPressure, predicted, restart_state, leftGap]
  simp only [hrow, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    weights, hl, hr, min_eq_left (show a.val ≤ 2*middle k-a.val by omega),
    min_eq_left (show a.val+1 ≤ 2*middle k-(a.val+1) by omega), Nat.cast_mul]

theorem GeometryInput.ordinary_band (h : GeometryInput hN r u) (a : Fin (N+1))
    (he : leftPressure hN u 1 a =
      (↑(leftMass k a.val * leftMass k (a.val+1)):ℝ) * leftGap hN (u+1) a) :
    GapBand k a.val (leftGap hN (u+1) a) := by
  have hk : 0 < k := Nat.zero_lt_of_lt h.rank
  have hq : (q:ℝ) = 1000000000000 := by norm_num [q]
  have hl := ((floor_close hk).trans (h.lower a)).trans_eq he
  have hu := he.symm.le.trans (h.upper a)
  rcases (show a.val = 0 ∨ a.val = 1 ∨ 2 ≤ a.val by omega) with ha | ha | ha
  · rw [ha, (prefix_products k).1] at hl hu
    have hm := large_crowd hk
    have hm' : 0 < (crowd k:ℝ) := by linarith only [hm,hq]
    refine ⟨⟨?_,?_⟩,fun _ => ?_,by omega,by omega,by omega⟩
    · exact pos_of_mul_pos_right (by linarith only [hl,hq] :
        0 < (crowd k:ℝ) * leftGap hN (u+1) a) hm'.le
    · apply le_of_mul_le_mul_left _ hm'
      linarith only [hu,hm,hq]
    · rw [div_lt_iff₀ hm']
      linarith only [hl,hq]
  · have hlo := (h.lower a).trans_eq he
    rw [ha, (prefix_products k).2.1] at hl hlo
    have hq' : 0 < (q:ℝ) := by linarith only [hq]
    have hwide : 64/100 ≤ leftGap hN (u+1) a := by
      apply le_of_mul_le_mul_left _ hq'
      linarith only [hl,hq]
    refine ⟨⟨by linarith only [hwide],h.edge a ha⟩,by omega,fun _ => ?_,
      fun _ => by linarith only [hwide], fun _ _ => hwide⟩
    apply le_of_mul_le_mul_left _ hq'
    refine le_trans ?_ hlo
    unfold floorPressure
    exact le_of_eq (by ring)
  · obtain ⟨hlo,hhi,hwide⟩ := gap_product k a.val ha
    have hp : 0 < (↑(leftMass k a.val * leftMass k (a.val+1)):ℝ) := by linarith only [hlo]
    have hshort : 39/100 ≤ leftGap hN (u+1) a := by
      apply le_of_mul_le_mul_left _ hp
      linarith only [hl,hhi,hq]
    refine ⟨⟨by linarith only [hshort],?_⟩,by omega,by omega,fun _ => hshort,fun _ hn => ?_⟩
    · apply le_of_mul_le_mul_left _ hp
      linarith only [hu,hlo,hq]
    · apply le_of_mul_le_mul_left _ hp
      linarith only [hl,hwide hn,hq]

#print axioms ordinary_pressure
#print axioms GeometryInput.ordinary_band


/-- The old activated block acts on arbitrary later gaps. -/
theorem paired_pressure (hN : N+1 = middle k) (f g : Fin (N+1))
    (hp : PairRows (stiffness (weights k) 1 (state k u)) (mobility (weights k) 1 (state k u))
      (halfGap (half_length hN) f) (halfGap (half_length hN) g)) (t : ℕ) :
    leftPressure hN u t f = 2*(q:ℝ)*leftGap hN (u+t) f +
      (leftGap hN (u+t) f + leftGap hN (u+t) g) ∧
    leftPressure hN u t g = 2*(q:ℝ)*leftGap hN (u+t) g +
      (leftGap hN (u+t) f + leftGap hN (u+t) g) := by
  let e := halfGap (half_length hN)
  let K := stiffness (weights k) 1 (state k u)
  have hfg : e f ≠ e g := by have hx : (e g).val = (e f).val+1 := hp.next; omega
  have hL (j) : K (e f) j = (if j = e f then (c:ℝ)+1 else 0) +
      (if j = e g then 1 else 0) := by
    refine (hp.left j).trans ?_
    unfold e at *
    split_ifs <;> first | omega | ring
  have hR (j) : K (e g) j = (if j = e f then 1 else 0) +
      (if j = e g then (c:ℝ)+1 else 0) := by
    refine (hp.right j).trans ?_
    unfold e at *
    split_ifs <;> first | omega | ring
  unfold K e at hL hR
  unfold leftPressure oldPressure predicted leftGap
  erw [restart_state]
  simp only [hL, hR, add_mul,
    ite_mul, zero_mul, one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, show (c:ℝ) = 2*(q:ℝ) by norm_num [c,q]]
  constructor <;> ring

namespace GeometryInput

/-- The cap strictly below one unit of excess keeps every existing
two-step contact and bounds each of its two gaps. -/
theorem paired (h : GeometryInput hN r u) (f g : Fin (N+1))
    (hp : PairRows (stiffness (weights k) 1 (state k u)) (mobility (weights k) 1 (state k u))
      (halfGap (half_length hN) f) (halfGap (half_length hN) g)) :
    leftGap hN (u+1) f + leftGap hN (u+1) g ≤ 1 ∧
    (48/100 ≤ leftGap hN (u+1) f ∧ leftGap hN (u+1) f ≤ 52/100) ∧
    (48/100 ≤ leftGap hN (u+1) g ∧ leftGap hN (u+1) g ≤ 52/100) := by
  have hk : 0 < k := Nat.zero_lt_of_lt h.rank
  obtain ⟨hF,hG⟩ := paired_pressure hN f g hp 1
  have hbound (a) : (q:ℝ)-1 ≤ leftPressure hN u 1 a ∧
      leftPressure hN u 1 a ≤ (q:ℝ)+11/10 := by
    constructor <;> linarith only [h.upper a, h.lower a, floor_close hk]
  refine ⟨(pulse_span (by positivity) hF hG).mpr ?_,
    pulse_gap_bounds (by norm_num [q]) hF hG (hbound f) (hbound g)⟩
  linarith only [h.upper f, h.upper g]

private theorem active_band (h : GeometryInput hN r u)
    (a b : Fin (2*middle k)) (hb : BlockSites k (state k u) a b)
    (i : Fin (N+1)) (hi : i.val = a.val ∨ i.val = b.val) :
    GapBand k i.val (leftGap hN (u+1) i) := by
  have hside := hb.side
  have hab := hb.next
  have hL : a.castSucc.val = a.val := rfl
  have hR : b.succ.val = a.val+2 := by simp only [Fin.val_succ, hab]
  obtain ⟨j,hj,hplace⟩ := h.skips a.castSucc b.succ hR hb.hit
  have hm : middle k = 8+2*pads k+4*k := rfl
  have hj' := hj.trans h.rank
  have hj0 : 7 ≤ i.val := by omega
  have hn : Narrow k i.val := .inr (.inr ⟨j,hj',by omega⟩)
  let f : Fin (N+1) := ⟨a.val, by omega⟩
  let g : Fin (N+1) := ⟨b.val, by omega⟩
  have hp := h.paired f g (hb.rows h.geometry h.skips)
  have hi' : i = f ∨ i = g := hi.imp (fun he => Fin.ext he) (fun he => Fin.ext he)
  have hb' : 48/100 ≤ leftGap hN (u+1) i ∧ leftGap hN (u+1) i ≤ 52/100 := by
    rcases hi' with he | he <;> rw [he]
    · exact hp.2.1
    · exact hp.2.2
  exact ⟨⟨by linarith only [hb'.1],by linarith only [hb'.2]⟩,by omega,by omega,
    fun _ => by linarith only [hb'.1],fun _ he => (he hn).elim⟩

theorem band (h : GeometryInput hN r u) (i : Fin (N+1)) :
    GapBand k i.val (leftGap hN (u+1) i) := by
  let e := halfGap (half_length hN)
  rcases classify_sites (Nat.zero_lt_of_lt h.rank) h.rank.le h.geometry h.skips (e i) with
    ho|⟨g,hg⟩|⟨f,hf⟩
  · exact h.ordinary_band i (ordinary_pressure ho 1)
  · exact h.active_band _ _ hg i (.inl rfl)
  · exact h.active_band _ _ hf i (.inr rfl)

end GeometryInput

#print axioms paired_pressure
#print axioms GeometryInput.paired
#print axioms GeometryInput.band

end HK.Wire.Plan
