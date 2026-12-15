import Challenge
import PulseCap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Strict pressure inequalities for an unopened triple of masses 1,c,1.
F and G are its two old pressures. U is immediately to the right.
The original spring law still applies to the tentative new gaps. -/

namespace HK.Wire

variable {c d q F G U g h h' v₁ v₂ : ℝ}

/-- The tentative right pressure before testing the new span. The
central velocity uses mass c and the right singleton sees mass d. -/
theorem right_recurrence (hc : 0 < c) (hd : 1 < d)
    (hG : G = c*h) (hv₁ : v₁ = (G-F)/(c*(c+2)))
    (hv₂ : v₂ = (U-G)/(c+d+1)) (hright : h' = h + v₂ - v₁) :
    c*h' = G + (F-G)/(c+2) + c/(c+d+1)*(U-G) := by
  have hd₀ : 0 < d := by linarith
  rw [hright, hv₁, hv₂, hG]
  field_simp
  ring

/-- Grouping the two inside pressures isolates the strictly positive
coefficient c(d−1)/((c+2)(c+d+1)) of the right pressure surplus. -/
theorem right_strict (hc : 0 < c) (hd : 1 < d)
    (hs : 2*q < F+G) (hg : q < G) (hu : q ≤ U) :
    q < G + (F-G)/(c+2) + c/(c+d+1)*(U-G) := by
  have hd₀ : 0 < d := by linarith
  have he : G + (F-G)/(c+2) + c/(c+d+1)*(U-G) - q =
      (F+G-2*q)/(c+2) + (c*(d-1))/((c+2)*(c+d+1))*(G-q) +
        c/(c+d+1)*(U-q) := by
    field_simp
    ring
  apply sub_pos.mp
  rw [he]
  exact add_pos_of_pos_of_nonneg
    (add_pos (div_pos (sub_pos.mpr hs) (by positivity))
      (mul_pos (div_pos (mul_pos hc (sub_pos.mpr hd)) (by positivity)) (sub_pos.mpr hg)))
    (mul_nonneg (by positivity) (sub_nonneg.mpr hu))

theorem tentative_right_strict (hc : 0 < c) (hd : 1 < d)
    (hG : G = c*h) (hv₁ : v₁ = (G-F)/(c*(c+2)))
    (hv₂ : v₂ = (U-G)/(c+d+1)) (hright : h' = h + v₂ - v₁)
    (hs : 2*q < F+G) (hg : q < G) (hu : q ≤ U) :
    q < c*h' := by
  rw [right_recurrence hc hd hG hv₁ hv₂ hright]
  exact right_strict hc hd hs hg hu

/-- At radius one and c = 2q, the tentative ordinary pressures give
the exact switching test, including equality. -/
theorem unopened_span (hq : 0 < q) (hF : F = 2*q*g) (hG : G = 2*q*h) :
    g+h ≤ 1 ↔ F+G ≤ 2*q := by
  rw [hF, hG, ← mul_add]
  have hp : 0 < 2*q := by positivity
  exact ⟨fun hs => (mul_le_mul_of_nonneg_left hs hp.le).trans_eq (mul_one _),
    fun hs => le_of_mul_le_mul_left (by rwa [mul_one]) hp⟩

variable {n : ℕ}

/-- A stochastic row supported on a strictly positive suffix relative
to q preserves strictness. No uniform lower bound on the entries is needed. -/
theorem strict_suffix_row (p A : Fin n → ℝ) (g : Fin n)
    (ha : ∀ j, 0 ≤ A j) (hsum : ∑ j, A j = 1)
    (hpre : ∀ j, j < g → A j = 0) (htail : ∀ j, g ≤ j → q < p j) :
    q < ∑ j, A j * p j := by
  have hex : ∃ j, 0 < A j := by
    by_contra! hall
    have hle := Finset.sum_nonpos (s := Finset.univ) (fun j _ => hall j)
    linarith only [hsum, hle]
  obtain ⟨i, hi⟩ := hex
  have hgi : g ≤ i := le_of_not_gt fun hlt => hi.ne' (hpre i hlt)
  calc
    q = ∑ j, A j * q := by rw [← Finset.sum_mul, hsum, one_mul]
    _ < _ := by
      apply Finset.sum_lt_sum
      · intro j _
        rcases lt_or_ge j g with h | h
        · simp [hpre j h]
        · exact mul_le_mul_of_nonneg_left (htail j h).le (ha j)
      · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (htail i hgi) hi⟩

/-- On a switching step the entire tentative prefix is below q, even
if the span is exactly one. The order assumption is only on clipped values. -/
theorem switch_prefix (p : Fin n → ℝ) (f g : Fin n)
    (hclip : Monotone fun i => min (p i - q) 0)
    (hs : p f + p g ≤ 2*q) (hg : q < p g) :
    p f < q ∧ ∀ i, i ≤ f → p i ≤ p f := by
  have hf : p f < q := by linarith only [hs, hg]
  refine ⟨hf, ?_⟩
  intro i hi
  have hc : min (p i - q) 0 ≤ min (p f - q) 0 := hclip hi
  rw [min_eq_left (sub_nonpos.mpr hf.le)] at hc
  rcases le_total (p i - q) 0 with hl | hr
  · rw [min_eq_left hl] at hc
    exact (sub_le_sub_iff_right q).mp hc
  · rw [min_eq_right hr] at hc
    linarith only [hc, hf]

/-- Once the extra link is admitted, its span is added to both
pressures. The floor q − 1/10 supplies a surplus of at least 1/2. -/
theorem activation_lift (hq : 100 ≤ q)
    (hF : F = 2*q*g) (hG : G = 2*q*h)
    (hf : q-1/10 ≤ F) (hg : q-1/10 ≤ G) :
    q+1/2 ≤ F + (g+h) ∧ q+1/2 ≤ G + (g+h) := by
  have hw : 3/5 ≤ g+h := by
    apply le_of_mul_le_mul_left _ (by linarith only [hq] : 0 < 2*q)
    linarith only [hq, hf, hg, hF, hG]
  constructor <;> linarith only [hf, hg, hw]

/-- Apply the sign test and the pressure jump at the same switching
step. The prefix uses tentative values and the strict suffix uses
the pressures after the new link has been included. -/
theorem activation_switch (hq : 100 ≤ q) (p : Fin n → ℝ) (f r : Fin n)
    (hclip : Monotone fun i => min (p i - q) 0)
    (hF : p f = 2*q*g) (hG : p r = 2*q*h)
    (hf : q-1/10 ≤ p f) (hr : q < p r) (hspan : g+h ≤ 1) :
    p f < q ∧ (∀ i, i ≤ f → p i ≤ p f) ∧
      q < p f + (g+h) ∧ q < p r + (g+h) := by
  have hs := (unopened_span (by linarith only [hq]) hF hG).mp hspan
  obtain ⟨hne, hpre⟩ := switch_prefix p f r hclip hs hr
  obtain ⟨hl, hu⟩ := activation_lift hq hF hG hf (by linarith only [hr])
  exact ⟨hne, hpre, by linarith only [hl], by linarith only [hu]⟩

/-- Raising the suffix to pressures above q preserves clipped order
when the prefix itself is unchanged. -/
theorem clipped_after_activation (p p' : Fin n → ℝ) (f : Fin n)
    (hclip : Monotone fun i => min (p i - q) 0)
    (hpre : ∀ i, i < f → p' i = p i) (hsuf : ∀ i, f ≤ i → q < p' i) :
    Monotone fun i => min (p' i - q) 0 := by
  intro i j hij
  dsimp only
  rcases lt_or_ge j f with h | h
  · rw [hpre i (hij.trans_lt h), hpre j h]
    exact hclip hij
  · rw [min_eq_right (sub_nonneg.mpr (hsuf j h).le)]
    exact min_le_right _ _

#print axioms right_recurrence
#print axioms right_strict
#print axioms tentative_right_strict
#print axioms unopened_span
#print axioms strict_suffix_row
#print axioms switch_prefix
#print axioms activation_lift
#print axioms activation_switch
#print axioms clipped_after_activation

end HK.Wire
