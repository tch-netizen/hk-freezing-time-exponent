import Challenge
import Clipped
import RowFormula

/-! Cumulative inequalities for neighbouring rows of the pressure operator.
Cross products avoid assigning a ratio to a prefix of zero mass. -/

namespace HK.Wire

variable {n : ℕ} {A B : Fin n → ℝ}

noncomputable def rowPrefix (A : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≤ k), A j

def CumulativeOrder (A B : Fin n → ℝ) : Prop :=
  ∀ k h : Fin n, k ≤ h → rowPrefix A h * rowPrefix B k ≤ rowPrefix A k * rowPrefix B h

theorem CumulativeOrder.clipped (hc : CumulativeOrder A B)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (hsa : ∑ i, A i = 1) (hsb : ∑ i, B i = 1)
    (u : Fin n → ℝ) (hu : Monotone fun j => min (u j) 0) :
    min (∑ i, A i * u i) 0 ≤ min (∑ i, B i * u i) 0 :=
  clipped_order A B u hb (clipped_rows_of_cross A B ha hb hsa hsb hc) hu

#print axioms CumulativeOrder.clipped

private theorem prefix_nonneg (ha : ∀ i, 0 ≤ A i) (k : Fin n) : 0 ≤ rowPrefix A k :=
  Finset.sum_nonneg fun j _ => ha j

private theorem prefix_mono (ha : ∀ i, 0 ≤ A i) : Monotone (rowPrefix A) := by
  intro k h hkh
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ (fun j hj => hj.trans hkh)) (fun j _ _ => ha j)

private theorem prefix_step_eq (A : Fin n → ℝ) (i j : Fin n) (hij : j.val = i.val+1) :
    rowPrefix A j = rowPrefix A i + A j := by
  have he : (Finset.univ.filter fun t => t ≤ j).erase j =
      Finset.univ.filter fun t => t ≤ i := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    omega
  unfold rowPrefix
  rw [← he]
  exact (Finset.sum_erase_add _ A (by simp)).symm

/-- When the overlap is contained in columns i and j=i+1,
only the prefixes through i and j require a numerical comparison. -/
theorem cumulative_adjacent (ha : ∀ t, 0 ≤ A t) (hb : ∀ t, 0 ≤ B t)
    (hsa : ∑ t, A t = 1) (i j : Fin n) (hij : j.val = i.val+1)
    (hta : ∀ t, j < t → A t = 0) (htb : ∀ t, t < i → B t = 0)
    (hcheck : B i ≤ (1-A j)*(B i+B j)) : CumulativeOrder A B := by
  have hfull (k : Fin n) (hk : j ≤ k) : rowPrefix A k = 1 := by
    refine Eq.trans ?_ hsa
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro t _ ht
    apply hta
    exact hk.trans_lt (lt_of_not_ge fun h =>
      ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hzero (k : Fin n) (hk : k < i) : rowPrefix B k = 0 :=
    Finset.sum_eq_zero fun t ht => htb t (((Finset.mem_filter.mp ht).2).trans_lt hk)
  have hbi : rowPrefix B i = B i := by
    unfold rowPrefix
    rw [Finset.sum_eq_single i]
    · exact fun t ht hne => htb t (lt_of_le_of_ne (Finset.mem_filter.mp ht).2 hne)
    · simp
  have hbj := prefix_step_eq B i j hij
  rw [hbi] at hbj
  have hai : rowPrefix A i = 1-A j := by
    rw [eq_sub_iff_add_eq, ← prefix_step_eq A i j hij, hfull j le_rfl]
  intro k h hkh
  rcases lt_trichotomy k i with hk | hk | hk
  · rw [hzero k hk, mul_zero]
    exact mul_nonneg (prefix_nonneg ha k) (prefix_nonneg hb h)
  · subst k
    rcases hkh.eq_or_lt with he | he
    · rw [he]
    have hj : j ≤ h := by omega
    rw [hfull h hj, one_mul, hbi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (prefix_mono hb hj) (prefix_nonneg ha i))
    rwa [hai, hbj]
  · have hj : j ≤ k := by omega
    rw [hfull k hj, hfull h (hj.trans hkh), one_mul, one_mul]
    exact prefix_mono hb hkh

#print axioms cumulative_adjacent

/-- Inside a switched pair, the first row is a fixed multiple of the
second up to but excluding g. Beyond g the first row is pointwise smaller. -/
theorem cumulative_pair {r : ℝ} (hb : ∀ t, 0 ≤ B t)
    (hsa : ∑ t, A t = 1) (hsb : ∑ t, B t = 1)
    (g : Fin n) (he : ∀ t, t < g → A t = r*B t)
    (hle : ∀ t, A t ≤ r*B t) (ht : ∀ t, g < t → A t ≤ B t) :
    CumulativeOrder A B := by
  intro k h hkh
  rcases lt_or_ge k g with hk | hk
  · have heq : rowPrefix A k = r*rowPrefix B k := by
      unfold rowPrefix
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht => he t (((Finset.mem_filter.mp ht).2).trans_lt hk)
    have hub : rowPrefix A h ≤ r*rowPrefix B h := by
      unfold rowPrefix
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => hle t
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_right hub (prefix_nonneg hb k)]
  · have hd (j : Fin n) (hj : j ∉ Finset.univ.filter (fun t => t ≤ k)) :
        0 ≤ B j - A j := by
      apply sub_nonneg.mpr
      exact ht j (hk.trans_lt (lt_of_not_ge fun h =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    have h₁ : rowPrefix B k - rowPrefix A k ≤ (∑ t, B t) - ∑ t, A t := by
      unfold rowPrefix
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ => hd j)
    have h₂ : rowPrefix B k - rowPrefix A k ≤ rowPrefix B h - rowPrefix A h := by
      unfold rowPrefix
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.monotone_filter_right _ (fun j hj => hj.trans hkh)) (fun j _ => hd j)
    rw [hsa, hsb, sub_self] at h₁
    have h₃ := sub_nonpos.mp h₁
    have h₄ := sub_nonneg.mpr (prefix_mono hb hkh)
    linarith only [mul_le_mul_of_nonneg_right h₂ (prefix_nonneg hb k),
      mul_le_mul_of_nonneg_right h₃ h₄]

#print axioms cumulative_pair

variable {K : Matrix (Fin n) (Fin n) ℝ} {v : Fin (n+1) → ℝ}
variable {x y z u t c d : ℝ}

private theorem ordinary_corner (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hu : u ≤ 1/(y*(x+y+z))) (ht : t ≤ 1/(z*(y+z))) :
    y*z*u ≤ (1-x*y*u)*(y*z*u + (1-y*z*u-y*z*t)) := by
  have h₁ : y*z*u ≤ z/(x+y+z) := by
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ y*z)).trans_eq ?_
    field_simp
    ring
  have h₂ : (y+z)/(x+y+z) ≤ 1-x*y*u := by
    have he : 1-x*y*(1/(y*(x+y+z))) = (y+z)/(x+y+z) := by field_simp; ring
    rw [← he]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hu (by positivity)) _
  have h₃ : z/(y+z) ≤ y*z*u + (1-y*z*u-y*z*t) := by
    have he : 1-y*z*(1/(z*(y+z))) = z/(y+z) := by field_simp; ring
    linarith only [he, mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ y*z)]
  refine h₁.trans ?_
  refine le_trans ?_ (mul_le_mul h₂ h₃ (by positivity) ((by positivity : 0 ≤ (y+z)/(x+y+z)).trans h₂))
  apply le_of_eq
  field_simp
  ring

/-- Two consecutive ordinary rows. Bounds on the shared and right
mobilities allow endpoints and additional contacts at the right site. -/
theorem operator_cross_ordinary (i j : Fin n) (hij : j.val = i.val+1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hi : ∀ l, K i l = if l = i then x*y else 0)
    (hj : ∀ l, K j l = if l = j then y*z else 0)
    (hu : v i.succ ≤ 1/(y*(x+y+z))) (ht : v j.succ ≤ 1/(z*(y+z)))
    (ha : ∀ t, 0 ≤ operator K v i t) (hb : ∀ t, 0 ≤ operator K v j t)
    (hsa : ∑ t, operator K v i t = 1) :
    CumulativeOrder (operator K v i) (operator K v j) := by
  apply cumulative_adjacent ha hb hsa i j hij
  · intro t ht
    rw [operator_ordinary v i hi]
    split_ifs <;> first | rfl | omega
  · intro t ht
    rw [operator_ordinary v j hj]
    split_ifs <;> first | rfl | omega
  · rw [operator_ordinary v j hj i, operator_ordinary v i hi j, operator_ordinary v j hj j,
      show j.castSucc = i.succ from Fin.ext hij]
    split_ifs <;> first | omega | exact ordinary_corner hx hy hz hu ht

#print axioms operator_cross_ordinary

private theorem before_corner (hc : 0 < c) (hd : 0 < d) :
    (c+1)/(c+d+2) = (1-d*(1/(c+d+2)))*
      ((c+1)/(c+d+2) + (1-(c+1)/(c+d+2)-1/(c+2))) := by
  field_simp
  ring

/-- The last ordinary row and the first row of a switched pair. The
first two nonzero cumulative ratios coincide. -/
theorem operator_cross_before (i f g : Fin n) (hif : f.val = i.val+1)
    (hfg : g.val = f.val+1) (hc : 0 < c) (hd : 0 < d)
    (hi : ∀ l, K i l = if l = i then d else 0)
    (hf : ∀ l, K f l = if l = f then c+1 else if l = g then 1 else 0)
    (hL : v f.castSucc = 1/(c+d+2)) (hM : v f.succ = 1/(c*(c+2)))
    (hR : v g.succ = 1/(c+d+2))
    (ha : ∀ t, 0 ≤ operator K v i t) (hb : ∀ t, 0 ≤ operator K v f t)
    (hsa : ∑ t, operator K v i t = 1) :
    CumulativeOrder (operator K v i) (operator K v f) := by
  have hleft := operator_pair_left f g hfg hc hd hf hL hM hR
  apply cumulative_adjacent ha hb hsa i f hif
  · intro t ht
    rw [operator_ordinary v i hi]
    split_ifs <;> first | rfl | omega
  · intro t ht
    rw [hleft]
    split_ifs <;> first | rfl | omega
  · rw [hleft i, operator_ordinary v i hi f, hleft f,
      show i.succ = f.castSucc from Fin.ext hif.symm, hL]
    split_ifs <;> first | omega | exact (before_corner hc hd).le

#print axioms operator_cross_before

private theorem after_corner (hc : 0 < c) (hd : 0 < d) (ht : t ≤ 1/(d*(d+2))) :
    d*(1/(c+d+2)) ≤ (1-(c+1)/(c+d+2))*
      (d*(1/(c+d+2)) + (1-d*(1/(c+d+2))-d*t)) := by
  have h₁ : d*t ≤ 1/(d+2) := by
    refine (mul_le_mul_of_nonneg_left ht hd.le).trans_eq ?_
    field_simp
  have h₂ : 0 ≤ 1-(c+1)/(c+d+2) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith only [hd]))
  have he : (1-(c+1)/(c+d+2))*(1-1/(d+2)) - d*(1/(c+d+2)) =
      1/((c+d+2)*(d+2)) := by field_simp; ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show 1-1/(d+2) ≤
    d*(1/(c+d+2)) + (1-d*(1/(c+d+2))-d*t) by linarith only [h₁]) h₂)
  exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ 1/((c+d+2)*(d+2))))

/-- The right row of a switched pair and the next ordinary row. The
rightmost mobility may vanish at a reflecting boundary. -/
theorem operator_cross_after (f g j : Fin n) (hfg : g.val = f.val+1)
    (hgj : j.val = g.val+1) (hc : 0 < c) (hd : 0 < d)
    (hg : ∀ l, K g l = if l = f then 1 else if l = g then c+1 else 0)
    (hj : ∀ l, K j l = if l = j then d else 0)
    (hL : v f.castSucc = 1/(c+d+2)) (hM : v f.succ = 1/(c*(c+2)))
    (hR : v g.succ = 1/(c+d+2)) (ht : v j.succ ≤ 1/(d*(d+2)))
    (ha : ∀ t, 0 ≤ operator K v g t) (hb : ∀ t, 0 ≤ operator K v j t)
    (hsa : ∑ t, operator K v g t = 1) :
    CumulativeOrder (operator K v g) (operator K v j) := by
  have hright := operator_pair_right f g hfg hc hd hg hL hM hR
  apply cumulative_adjacent ha hb hsa g j hgj
  · intro t ht
    rw [hright]
    split_ifs <;> first | rfl | omega
  · intro t ht'
    rw [operator_ordinary v j hj]
    split_ifs <;> first | rfl | omega
  · rw [operator_ordinary v j hj g, hright j, operator_ordinary v j hj j,
      show j.castSucc = g.succ from Fin.ext hgj, hR]
    split_ifs <;> first | omega | exact after_corner hc hd ht

#print axioms operator_cross_after

/-- The first two columns of an activated pair have coefficient ratio
c+1. At column g the difference between (c+1) times the second row
and the first row is c*d/(c+d+2). -/
theorem operator_cross_pair (f g : Fin n) (hfg : g.val = f.val+1)
    (hc : 0 < c) (hd : 0 < d)
    (hf : ∀ l, K f l = if l = f then c+1 else if l = g then 1 else 0)
    (hg : ∀ l, K g l = if l = f then 1 else if l = g then c+1 else 0)
    (hL : v f.castSucc = 1/(c+d+2)) (hM : v f.succ = 1/(c*(c+2)))
    (hR : v g.succ = 1/(c+d+2)) (hb : ∀ t, 0 ≤ operator K v g t)
    (hsa : ∑ t, operator K v f t = 1) (hsb : ∑ t, operator K v g t = 1) :
    CumulativeOrder (operator K v f) (operator K v g) := by
  have hleft := operator_pair_left f g hfg hc hd hf hL hM hR
  have hright := operator_pair_right f g hfg hc hd hg hL hM hR
  have hm : 1-(c+1)/(c+d+2)-1/(c+2) = (c+1)*(1/(c+2)-1/(c+d+2)) := by
    field_simp
    ring
  have he : ∀ t, t < g → operator K v f t = (c+1)*operator K v g t := by
    intro j hj
    rw [hleft j, hright j]
    split_ifs <;> first | omega | exact hm | ring1
  have ht : ∀ t, g < t → operator K v f t ≤ operator K v g t := by
    intro j hj
    have hlast : 1/(c+d+2) ≤ (c+1)/(c+d+2) :=
      div_le_div_of_nonneg_right (by linarith only [hc]) (by positivity)
    rw [hleft j, hright j]
    split_ifs <;> first | omega | exact hlast | exact le_rfl
  refine cumulative_pair hb hsa hsb g he ?_ ht
  intro j
  rcases lt_trichotomy j g with h | h | h
  · exact (he j h).le
  · subst j
    have hdif : (c+1)*(1-(c+1)/(c+d+2)-1/(c+2)) - (1/(c+2)-1/(c+d+2)) =
        c*d/(c+d+2) := by
      field_simp
      ring
    simp only [hleft g, hright g, if_neg (show g.val+1 ≠ f.val by omega),
      if_neg (show g ≠ f by omega), if_true]
    apply sub_nonneg.mp
    rw [hdif]
    positivity
  · exact (ht j h).trans (le_mul_of_one_le_left (hb j) (by linarith only [hc]))

#print axioms operator_cross_pair

end HK.Wire
