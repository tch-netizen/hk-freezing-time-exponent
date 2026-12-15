import Challenge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Local calculations for a chain containing masses d, 1, c, 1, d.
The two singleton sites hear one another. Write g,h for the two
inside gaps, F,G for the pressures across them, and L,U for the
pressures immediately outside. The radius is one.
-/

namespace HK.Wire

variable {q c d g h F G L U : ℝ}

theorem pulse_span (hc : 0 ≤ c) (hF : F = c*g + (g+h)) (hG : G = c*h + (g+h)) :
    g + h ≤ 1 ↔ F + G ≤ c + 2 := by
  have he : F + G = (c+2)*(g+h) := by rw [hF, hG]; ring
  rw [he]
  exact ⟨fun hle => (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ c+2)).trans_eq
    (mul_one _), fun hle => le_of_mul_le_mul_left (by rwa [mul_one]) (by positivity : 0 < c+2)⟩

#print axioms pulse_span

/-- Both gaps are close to one half even before using the span test. -/
theorem pulse_gap_bounds (hq : 100 ≤ q)
    (hF : F = (2*q)*g + (g+h)) (hG : G = (2*q)*h + (g+h))
    (hf : q-1 ≤ F ∧ F ≤ q + 11/10) (hg : q-1 ≤ G ∧ G ≤ q + 11/10) :
    (48/100 ≤ g ∧ g ≤ 52/100) ∧ (48/100 ≤ h ∧ h ≤ 52/100) := by
  have hp : 0 < 2*q := by linarith only [hq]
  have hs : F + G = (2*q+2)*(g+h) := by rw [hF, hG]; ring
  have hlo : 0 ≤ g+h := nonneg_of_mul_nonneg_right
    (by linarith only [hq, hf.1, hg.1, hs]) (by linarith only [hp] : 0 < 2*q+2)
  have hhi : g+h ≤ 2 := le_of_mul_le_mul_left
    (by linarith only [hq, hf.2, hg.2, hs]) (by linarith only [hp] : 0 < 2*q+2)
  constructor <;> constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    linarith only [hF, hG, hq, hlo, hhi, hf.1, hf.2, hg.1, hg.2]

#print axioms pulse_gap_bounds

/-- The left pressure after a simultaneous step. Exchange left and right
to get the right pressure. The two inner inputs have weight d/(c+d+2). -/
noncomputable def pulseRow (c d L F G U : ℝ) : ℝ :=
  ((c+1)*L + U + d*(((c+1)*F + G)/(c+2))) / (c+d+2)

theorem pulse_recurrence (hc : 0 < c) (hd : 0 ≤ d)
    (hF : F = c*g + (g+h)) (hG : G = c*h + (g+h))
    {v₀ v₁ v₂ g' h' : ℝ} (hv₀ : v₀ = (F-L)/(c+d+2))
    (hv₁ : v₁ = (G-F)/(c*(c+2))) (hv₂ : v₂ = (U-G)/(c+d+2))
    (hleft : g' = g + v₁ - v₀) (hright : h' = h + v₂ - v₁) :
    c*g' + (g'+h') = pulseRow c d L F G U ∧
    c*h' + (g'+h') = pulseRow c d U G F L := by
  rw [hleft, hright, hv₀, hv₁, hv₂, hF, hG]
  unfold pulseRow
  constructor <;> field_simp <;> ring

#print axioms pulse_recurrence

theorem pulse_expansion (hc : 0 ≤ c) (hd : 0 ≤ d) :
    pulseRow c d L F G U =
      (c+1)/(c+d+2)*L + d*(c+1)/((c+2)*(c+d+2))*F +
        d/((c+2)*(c+d+2))*G + 1/(c+d+2)*U := by
  unfold pulseRow
  field_simp
  ring

#print axioms pulse_expansion

theorem pulse_coefficients (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ (c+1)/(c+d+2) ∧ 0 ≤ d*(c+1)/((c+2)*(c+d+2)) ∧
    0 ≤ d/((c+2)*(c+d+2)) ∧ 0 ≤ 1/(c+d+2) ∧
    (c+1)/(c+d+2) + d*(c+1)/((c+2)*(c+d+2)) +
      d/((c+2)*(c+d+2)) + 1/(c+d+2) = 1 := by
  refine ⟨by positivity, by positivity, by positivity, by positivity, ?_⟩
  field_simp
  ring

#print axioms pulse_coefficients

theorem pulse_mono (hc : 0 ≤ c) (hd : 0 ≤ d)
    {L' F' G' U' : ℝ} (hl : L ≤ L') (hf : F ≤ F') (hg : G ≤ G') (hu : U ≤ U') :
    pulseRow c d L F G U ≤ pulseRow c d L' F' G' U' := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hl (by positivity)) hu)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hf (by positivity)) hg) (by positivity)) hd)

#print axioms pulse_mono

theorem pulse_constant (hc : 0 ≤ c) (hd : 0 ≤ d) (a b : ℝ) :
    pulseRow c d a b b a = a + d/(c+d+2)*(b-a) := by
  unfold pulseRow
  field_simp
  ring

#print axioms pulse_constant

/-- Only the pressure sums are needed for persistence of the new link. -/
theorem pulse_persistence (hc : 0 ≤ c) (hd : 0 ≤ d)
    {g' h' : ℝ} (hF : F = c*g + (g+h)) (hG : G = c*h + (g+h))
    (hleft : c*g' + (g'+h') = pulseRow c d L F G U)
    (hright : c*h' + (g'+h') = pulseRow c d U G F L)
    (hold : g+h ≤ 1) (hout : L+U ≤ c+2) : g'+h' ≤ 1 := by
  have hi := (pulse_span hc hF hG).mp hold
  have he : pulseRow c d L F G U + pulseRow c d U G F L =
      ((c+2)*(L+U) + d*(F+G))/(c+d+2) := by
    unfold pulseRow
    field_simp
    ring
  apply (pulse_span hc hleft.symm hright.symm).mpr
  rw [he, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hi hd,
    mul_le_mul_of_nonneg_left hout (by positivity : 0 ≤ c+2)]

#print axioms pulse_persistence

theorem pulse_cap (hq : 100 ≤ q)
    (hl : L ≤ q + 1/10) (hu : U ≤ q + 1/10)
    (hf : F ≤ q + 11/10) (hg : G ≤ q + 11/10) :
    pulseRow (2*q) (3*q/2) L F G U ≤ q + 3/5 ∧
    pulseRow (2*q) (3*q/2) U G F L ≤ q + 3/5 := by
  have hc : 0 ≤ 2*q := by linarith only [hq]
  have hd : 0 ≤ 3*q/2 := by linarith only [hq]
  have hb : pulseRow (2*q) (3*q/2) (q+1/10) (q+11/10) (q+11/10) (q+1/10) ≤ q+3/5 := by
    rw [pulse_constant hc hd, show q+11/10-(q+1/10) = 1 by ring, mul_one]
    have hr : (3*q/2)/(2*q+3*q/2+2) ≤ 1/2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hq])
    linarith only [hr]
  exact ⟨(pulse_mono hc hd hl hf hg hu).trans hb, (pulse_mono hc hd hu hg hf hl).trans hb⟩

#print axioms pulse_cap

/-- Pressure on the ordinary gap adjacent to the activated triple.
X and L are ordinary pressures and F is the inside pressure. -/
noncomputable def adjacentRow (c d X L F : ℝ) : ℝ :=
  X/(d+2) + ((c+2)/(c+d+2) - 1/(d+2))*L + d/(c+d+2)*F

variable {X : ℝ}

theorem adjacent_recurrence (hc : 0 ≤ c) (hd : 0 < d)
    {u u' v w : ℝ} (hl : L = d*u)
    (hv : v = (L-X)/(d*(d+2))) (hw : w = (F-L)/(c+d+2))
    (hu : u' = u + w - v) :
    d*u' = adjacentRow c d X L F := by
  rw [hu, hv, hw, hl]
  unfold adjacentRow
  field_simp
  ring

#print axioms adjacent_recurrence

theorem adjacent_coefficients (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ 1/(d+2) ∧ 0 ≤ (c+2)/(c+d+2) - 1/(d+2) ∧ 0 ≤ d/(c+d+2) ∧
    1/(d+2) + ((c+2)/(c+d+2) - 1/(d+2)) + d/(c+d+2) = 1 := by
  refine ⟨by positivity, sub_nonneg.mpr ?_, by positivity, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg hc hd, hc, hd]
  · field_simp
    ring

#print axioms adjacent_coefficients

theorem adjacent_mono (hc : 0 ≤ c) (hd : 0 ≤ d)
    {X' L' F' : ℝ} (hx : X ≤ X') (hl : L ≤ L') (hf : F ≤ F') :
    adjacentRow c d X L F ≤ adjacentRow c d X' L' F' := by
  obtain ⟨_, hmid, hr, _⟩ := adjacent_coefficients hc hd
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right hx (by positivity))
    (mul_le_mul_of_nonneg_left hl hmid)) (mul_le_mul_of_nonneg_left hf hr)

#print axioms adjacent_mono

theorem adjacent_constant (hc : 0 ≤ c) (hd : 0 ≤ d) (a b : ℝ) :
    adjacentRow c d a a b = a + d/(c+d+2)*(b-a) := by
  unfold adjacentRow
  field_simp
  ring

#print axioms adjacent_constant

theorem adjacent_cap (hq : 100 ≤ q)
    (hx : X ≤ q + 1/10) (hl : L ≤ q + 1/10) (hf : F ≤ q + 11/10) :
    adjacentRow (2*q) (3*q/2) X L F ≤ q + 3/5 := by
  have hc : 0 ≤ 2*q := by linarith only [hq]
  have hd : 0 ≤ 3*q/2 := by linarith only [hq]
  refine (adjacent_mono hc hd hx hl hf).trans ?_
  rw [adjacent_constant hc hd, show q+11/10-(q+1/10) = 1 by ring, mul_one]
  have hr : (3*q/2)/(2*q+3*q/2+2) ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hq])
  linarith only [hr]

#print axioms adjacent_cap

end HK.Wire
