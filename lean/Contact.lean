import Challenge
import Flow
import PulseKernel
import Mathlib.Algebra.BigOperators.Fin

/-! Pressure on a path with optional contacts between sites two steps apart.
All formulas use the actual weighted graph. No separation between extra
contacts is required. -/

noncomputable section
namespace HK.Wire

variable {n : ℕ}

/-- The weight of a contact from site t to site t+2, zero at the right
boundary or when the contact is absent. -/
def skipWeight (w : Fin (n+1) → ℕ) (R : ℝ) (x : Fin (n+1) → ℝ) (t : Fin n) : ℝ :=
  if h : t.val+1 < n then link w R x t.castSucc ⟨t.val+2, Nat.succ_lt_succ h⟩ else 0

/-- The gaps covered by a length-two contact starting at t. -/
def pairMask (t a : Fin n) : ℝ := if t.val ≤ a.val ∧ a.val ≤ t.val+1 then 1 else 0

theorem skipWeight_eq (w : Fin (n+1) → ℕ) (R : ℝ) (x : Fin (n+1) → ℝ)
    (t : Fin n) (j : Fin (n+1)) (hj : j.val = t.val+2) :
    skipWeight w R x t = if j ∈ heard R x t.castSucc then
      (w t.castSucc : ℝ) * w j else 0 := by
  have ht : t.val+1 < n := by omega
  have he : (⟨t.val+2, Nat.succ_lt_succ ht⟩ : Fin (n+1)) = j := Fin.ext hj.symm
  rw [skipWeight, dif_pos ht, he]
  simp [link, heard]

theorem pairMask_eq (t a : Fin n) (j : Fin (n+1)) (hj : j.val = t.val+2) :
    pairMask t a = spans t.castSucc j a := by
  have ht : t.castSucc.val = t.val := rfl
  simp only [pairMask, spans, ht, hj, Nat.lt_succ_iff]

private theorem band_sum (f : Fin (n+1) → Fin (n+1) → ℝ)
    (hz : ∀ i j, ¬ (i.val < j.val ∧ j.val ≤ i.val+2) → f i j = 0) :
    (∑ i, ∑ j, f i j) =
      (∑ t : Fin n, f t.castSucc t.succ) +
      ∑ t : Fin n, if h : t.val+1 < n then
        f t.castSucc ⟨t.val+2, Nat.succ_lt_succ h⟩ else 0 := by
  have hend : (∑ j, f (Fin.last n) j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact hz _ _ (by simp only [Fin.val_last]; omega)
  rw [Fin.sum_univ_castSucc, hend, add_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have ht : t.castSucc.val = t.val := rfl
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t.succ)]
  congr 1
  by_cases h : t.val+1 < n
  · let b : Fin (n+1) := ⟨t.val+2, Nat.succ_lt_succ h⟩
    have hb : b.val = t.val+2 := rfl
    rw [dif_pos h, Finset.sum_eq_single b]
    · intro j hj hne
      have hj₁ : j.val ≠ t.val+1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hj₂ : j.val ≠ b.val := fun h => hne (Fin.ext h)
      exact hz _ _ (by omega)
    · exact fun hbad => (hbad (Finset.mem_erase.mpr
        ⟨by simp only [ne_eq, Fin.ext_iff, Fin.val_succ, hb]; omega, Finset.mem_univ _⟩)).elim
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro j hj
    have hj₁ : j.val ≠ t.val+1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    exact hz _ _ (by omega)

variable {R : ℝ} {x : Fin (n+1) → ℝ}

/-- Each consecutive edge gives one diagonal element. Each extra edge
adds its weight to the four entries of its two-gap block. -/
theorem stiffness_contacts (w : Fin (n+1) → ℕ)
    (hnear : ∀ t : Fin n, t.succ ∈ heard R x t.castSucc)
    (hfar : ∀ i j, j ∈ heard R x i → j.val ≤ i.val+2) (a b : Fin n) :
    stiffness w R x a b =
      (if b = a then (w a.castSucc : ℝ) * w a.succ else 0) +
      ∑ t, skipWeight w R x t * pairMask t a * pairMask t b := by
  have hz (i j : Fin (n+1)) (h : ¬ (i.val < j.val ∧ j.val ≤ i.val+2)) :
      link w R x i j * spans i j a * spans i j b = 0 := by
    by_cases hlink : |x j - x i| ≤ R
    · have hdist := hfar i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlink⟩)
      have he : spans i j a = 0 := if_neg (by omega)
      rw [he, mul_zero, zero_mul]
    · rw [link, if_neg hlink, zero_mul, zero_mul]
  have one (t u : Fin n) :
      spans t.castSucc t.succ u = if u = t then 1 else 0 := by
    have he : (t.castSucc.val ≤ u.val ∧ u.val < t.succ.val) ↔ u = t := by
      change (t.val ≤ u.val ∧ u.val < t.val+1) ↔ u = t
      rw [Fin.ext_iff]
      omega
    simp only [spans, he]
  rw [stiffness, Matrix.of_apply, band_sum _ hz]
  congr 1
  · rw [Finset.sum_eq_single a]
    · have ha := (Finset.mem_filter.mp (hnear a)).2
      simp only [one, link, if_pos ha, if_true, mul_one]
      split <;> simp_all only [mul_one, mul_zero]
    · intro t _ ht
      rw [one, if_neg (Ne.symm ht), mul_zero, zero_mul]
    · simp
  · apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t.val+1 < n
    · rw [skipWeight, dif_pos ht, dif_pos ht,
        pairMask_eq t a ⟨t.val+2, Nat.succ_lt_succ ht⟩ rfl,
        pairMask_eq t b ⟨t.val+2, Nat.succ_lt_succ ht⟩ rfl]
    · rw [skipWeight, dif_neg ht, dif_neg ht, zero_mul, zero_mul]

/-- Contacts of length at most two make the stiffness tridiagonal. -/
theorem stiffness_far_zero (w : Fin (n+1) → ℕ)
    (hnear : ∀ t : Fin n, t.succ ∈ heard R x t.castSucc)
    (hfar : ∀ i j, j ∈ heard R x i → j.val ≤ i.val+2) (a b : Fin n)
    (hab : a.val+1 < b.val ∨ b.val+1 < a.val) : stiffness w R x a b = 0 := by
  rw [stiffness_contacts w hnear hfar, if_neg (by omega : b ≠ a), zero_add]
  apply Finset.sum_eq_zero
  intro t _
  unfold pairMask
  split_ifs <;> first | simp only [mul_zero, zero_mul] | omega

theorem stiffness_next (w : Fin (n+1) → ℕ)
    (hnear : ∀ t : Fin n, t.succ ∈ heard R x t.castSucc)
    (hfar : ∀ i j, j ∈ heard R x i → j.val ≤ i.val+2) (a b : Fin n)
    (hab : b.val = a.val+1) : stiffness w R x a b = skipWeight w R x a := by
  rw [stiffness_contacts w hnear hfar, if_neg (by omega : b ≠ a), zero_add,
    Finset.sum_eq_single a]
  · simp [pairMask, hab]
  · intro t _ ht
    unfold pairMask
    split_ifs <;> first | simp only [mul_zero, zero_mul] | omega
  · simp

/-- The old stiffness can be evaluated on any new profile y. Thus
the same link list computes both actual and tentative pressures. -/
theorem pressure_contacts_at (w : Fin (n+1) → ℕ)
    (hnear : ∀ t : Fin n, t.succ ∈ heard R x t.castSucc)
    (hfar : ∀ i j, j ∈ heard R x i → j.val ≤ i.val+2)
    (y : Fin (n+1) → ℝ) (a : Fin n) :
    (∑ b, stiffness w R x a b * gaps y b) =
      (w a.castSucc : ℝ) * w a.succ * gaps y a +
      ∑ t : Fin n, if h : t.val+1 < n then
        skipWeight w R x t * pairMask t a * (gaps y t + gaps y ⟨t.val+1, h⟩) else 0 := by
  simp only [stiffness_contacts w hnear hfar, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [mul_assoc, ← Finset.mul_sum]
  by_cases ht : t.val+1 < n
  · let j : Fin (n+1) := ⟨t.val+2, Nat.succ_lt_succ ht⟩
    have hspan : (∑ b, pairMask t b * gaps y b) =
        gaps y t + gaps y ⟨t.val+1, ht⟩ := by
      simp only [pairMask_eq t _ j rfl]
      rw [span_gap_sum y _ _ (by change t.val ≤ t.val+2; omega)]
      unfold gaps
      change y j - y t.castSucc =
        y t.succ - y t.castSucc + (y j - y t.succ)
      ring
    rw [dif_pos ht, hspan]
  · simp [ht, skipWeight]

theorem pressure_contacts (w : Fin (n+1) → ℕ)
    (hnear : ∀ t : Fin n, t.succ ∈ heard R x t.castSucc)
    (hfar : ∀ i j, j ∈ heard R x i → j.val ≤ i.val+2) (a : Fin n) :
    pressure w R x (a.val+1) =
      (w a.castSucc : ℝ) * w a.succ * gaps x a +
      ∑ t : Fin n, if h : t.val+1 < n then
        skipWeight w R x t * pairMask t a * (gaps x t + gaps x ⟨t.val+1, h⟩) else 0 := by
  rw [pressure_matrix w R x a]
  exact pressure_contacts_at w hnear hfar x a

theorem stiffness_nonneg (w : Fin (n+1) → ℕ) (R : ℝ) (x : Fin (n+1) → ℝ)
    (a b : Fin n) : 0 ≤ stiffness w R x a b := by
  rw [stiffness, Matrix.of_apply]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  unfold link spans
  split_ifs <;> positivity

private theorem pairMask_sum (t : Fin n) (ht : t.val+1 < n) :
    (∑ b, pairMask t b) = 2 := by
  let u : Fin n := ⟨t.val+1, ht⟩
  have hu : u.val = t.val+1 := rfl
  have hm (b : Fin n) : pairMask t b =
      (if b = t then 1 else 0) + (if b = u then 1 else 0) := by
    unfold pairMask
    split_ifs <;> first | norm_num1; done | omega
  simp_rw [hm]
  rw [Finset.sum_add_distrib]
  norm_num

/-- Every extra contact adds equally to the diagonal and to the
off-diagonal row sum. The remaining margin is the consecutive product. -/
theorem stiffness_margin (w : Fin (n+1) → ℕ)
    (hnear : ∀ t : Fin n, t.succ ∈ heard R x t.castSucc)
    (hfar : ∀ i j, j ∈ heard R x i → j.val ≤ i.val+2) (a : Fin n) :
    (w a.castSucc : ℝ) * w a.succ +
      (∑ b ∈ Finset.univ.erase a, stiffness w R x a b) = stiffness w R x a a := by
  have off (b : Fin n) (hb : b ∈ Finset.univ.erase a) :
      stiffness w R x a b = ∑ t, skipWeight w R x t * pairMask t a * pairMask t b := by
    rw [stiffness_contacts w hnear hfar, if_neg (Finset.mem_erase.mp hb).1, zero_add]
  rw [Finset.sum_congr rfl off, stiffness_contacts w hnear hfar a a, if_pos rfl,
    Finset.sum_comm]
  apply congrArg (fun y : ℝ => (w a.castSucc : ℝ) * w a.succ + y)
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum]
  by_cases ht : t.val+1 < n
  · have hs := Finset.add_sum_erase Finset.univ (pairMask t) (Finset.mem_univ a)
    rw [pairMask_sum t ht] at hs
    by_cases he : t.val ≤ a.val ∧ a.val ≤ t.val+1
    · have ha : pairMask t a = 1 := if_pos he
      rw [ha] at hs
      rw [show (∑ b ∈ Finset.univ.erase a, pairMask t b) = 1 by linarith, ha]
    · rw [show pairMask t a = 0 from if_neg he, mul_zero, zero_mul, zero_mul]
  · simp [skipWeight, ht]

/-- A restriction discards only nonnegative off-diagonal entries. -/
theorem restricted_stiffness_margin {l : ℕ} {e : Fin l → Fin n} (he : Function.Injective e)
    (w : Fin (n+1) → ℕ)
    (hnear : ∀ t : Fin n, t.succ ∈ heard R x t.castSucc)
    (hfar : ∀ i j, j ∈ heard R x i → j.val ≤ i.val+2) (a : Fin l) :
    (w (e a).castSucc : ℝ) * w (e a).succ +
        (∑ b ∈ Finset.univ.erase a, (stiffness w R x).submatrix e e a b) ≤
      (stiffness w R x).submatrix e e a a := by
  have hsub : (Finset.univ.erase a).image e ⊆ Finset.univ.erase (e a) := by
    intro j hj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hb).1 (he h), Finset.mem_univ _⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := stiffness w R x (e a)) hsub
    (fun b _ _ => stiffness_nonneg w R x (e a) b)
  rw [Finset.sum_image (fun _ _ _ _ h => he h)] at hsum
  exact (add_le_add le_rfl hsum).trans_eq (stiffness_margin w hnear hfar (e a))

/-- Any injective selection of gaps has this form bound, even when
the selection cuts an extra contact at its boundary. -/
theorem restricted_stiffness_quadratic {l : ℕ} {e : Fin l → Fin n} (he : Function.Injective e)
    (w : Fin (n+1) → ℕ)
    (hnear : ∀ t : Fin n, t.succ ∈ heard R x t.castSucc)
    (hfar : ∀ i j, j ∈ heard R x i → j.val ≤ i.val+2)
    {q : ℝ} (hw : ∀ a, q ≤ (w (e a).castSucc : ℝ) * w (e a).succ)
    (u : Fin l → ℝ) :
    q * (∑ a, u a ^ 2) ≤ ∑ a, ∑ b, u a * (stiffness w R x).submatrix e e a b * u b :=
  quadratic_of_diagonal_dominance (K := (stiffness w R x).submatrix e e)
    (fun a b => stiffness_nonneg w R x (e a) (e b))
    (fun a b => stiffness_symm w R x (e a) (e b))
    (fun a => (add_le_add (hw a) le_rfl).trans
      (restricted_stiffness_margin he w hnear hfar a)) u

#print axioms skipWeight_eq
#print axioms pairMask_eq
#print axioms stiffness_contacts
#print axioms stiffness_far_zero
#print axioms stiffness_next
#print axioms pressure_contacts_at
#print axioms pressure_contacts
#print axioms stiffness_nonneg
#print axioms stiffness_margin
#print axioms restricted_stiffness_margin
#print axioms restricted_stiffness_quadratic

end HK.Wire
end
