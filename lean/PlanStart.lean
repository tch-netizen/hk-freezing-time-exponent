import Challenge
import Plan
import Flow
import Mathlib.Algebra.BigOperators.Intervals

/-! Initial geometry of the symmetric weighted chain at confidence radius one. -/

namespace HK.Wire

/-- For a path graph only the consecutive pair at a given cut can
contribute to its stiffness row, and it spans no other gap. -/
theorem stiffness_of_path {n : ℕ} (w : Fin (n+1) → ℕ) {R : ℝ}
    {x : Fin (n+1) → ℝ}
    (hx : ∀ i j, j ∈ heard R x i ↔ j.val ≤ i.val+1 ∧ i.val ≤ j.val+1)
    (a b : Fin n) :
    stiffness w R x a b =
      if b = a then (w a.castSucc : ℝ) * w a.succ else 0 := by
  have ha : a.castSucc.val = a.val := rfl
  have adj (i j : Fin (n+1)) :
      |x j - x i| ≤ R ↔ j.val ≤ i.val+1 ∧ i.val ≤ j.val+1 := by
    simpa only [heard, Finset.mem_filter, Finset.mem_univ, true_and] using hx i j
  have hz (i j : Fin (n+1)) (h : i ≠ a.castSucc ∨ j ≠ a.succ) :
      link w R x i j * spans i j a * spans i j b = 0 := by
    unfold link spans
    simp only [adj]
    by_cases he : j.val ≤ i.val+1 ∧ i.val ≤ j.val+1
    · rw [if_neg (show ¬ (i.val ≤ a.val ∧ a.val < j.val) by
        simp only [ne_eq, Fin.ext_iff, ha, Fin.val_succ] at h
        omega), mul_zero, zero_mul]
    · rw [if_neg he, zero_mul, zero_mul]
  rw [stiffness, Matrix.of_apply, Finset.sum_eq_single a.castSucc]
  · rw [Finset.sum_eq_single a.succ]
    · have hb : a.val ≤ b.val ∧ b.val < a.val+1 ↔ b = a := by
        rw [Fin.ext_iff]
        omega
      simp only [link, adj, spans, ha, Fin.val_succ, hb,
        le_refl, Nat.lt_succ_self, true_and, if_true]
      split_ifs <;> first | ring1 | omega
    · exact fun j _ hj => hz _ j (Or.inr hj)
    · simp
  · exact fun i _ hi => Finset.sum_eq_zero fun j _ => hz i j (Or.inl hi)
  · simp

theorem pressure_of_path {n : ℕ} (w : Fin (n+1) → ℕ) {R : ℝ}
    {x : Fin (n+1) → ℝ}
    (hx : ∀ i j, j ∈ heard R x i ↔ j.val ≤ i.val+1 ∧ i.val ≤ j.val+1)
    (a : Fin n) :
    pressure w R x (a.val+1) =
      (w a.castSucc : ℝ) * w a.succ * (x a.succ - x a.castSucc) := by
  rw [pressure_matrix w R x a]
  simp only [stiffness_of_path w hx, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, gaps]

#print axioms stiffness_of_path
#print axioms pressure_of_path

namespace Plan

variable {k : ℕ}

theorem crowd_ge_q (hk : 0 < k) : q ≤ crowd k := by
  have hp : 0 < padScale := Nat.pow_pos (by decide : 0 < q)
  exact ((Nat.le_mul_of_pos_left q (by decide : 0 < 1000)).trans
    (Nat.le_mul_of_pos_right _ hp)).trans (Nat.le_mul_of_pos_right _ hk)

/-- From site seven onward every edge joins a singleton to mass c or d.
This includes the final link to the middle site. -/
theorem tail_product (k i : ℕ) (hi : 7 ≤ i) :
    leftMass k i * leftMass k (i+1) = c ∨ leftMass k i * leftMass k (i+1) = d := by
  have odd (j : ℕ) (hj : 7 ≤ j) (ho : j % 2 = 1) : leftMass k j = 1 := by
    unfold leftMass
    split_ifs <;> omega
  have even (j : ℕ) (hj : 7 ≤ j) (he : j % 2 ≠ 1) :
      leftMass k j = c ∨ leftMass k j = d := by
    unfold leftMass
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
  by_cases ho : i % 2 = 1
  · rw [odd _ hi ho, one_mul]
    exact even _ (by omega) (by omega)
  · rw [odd (i+1) (by omega) (by omega), mul_one]
    exact even _ hi ho

/-- Exact products in the exceptional prefix. -/
theorem prefix_products (k : ℕ) :
    leftMass k 0 * leftMass k 1 = crowd k ∧
    leftMass k 1 * leftMass k 2 = q ∧
    leftMass k 2 * leftMass k 3 = c ∧
    leftMass k 3 * leftMass k 4 = d ∧
    leftMass k 4 * leftMass k 5 = d ∧
    leftMass k 5 * leftMass k 6 = 2500000000000 ∧
    leftMass k 6 * leftMass k 7 = 1250000000000 := by
  simp [leftMass, q, c, d]

private theorem product_bounds (k i : ℕ) (hi : 2 ≤ i) :
    let a := leftMass k i * leftMass k (i+1)
    1250000000000 ≤ a ∧ a ≤ 2500000000000 ∧
      (i ≠ 5 → a ≤ 2000000000000) ∧ (i = 4 ∨ i = 6 → a ≤ 1500000000000) := by
  dsimp only
  by_cases h : 7 ≤ i
  · rcases tail_product k i h with he | he <;> rw [he] <;> simp only [c, d] <;> omega
  obtain ⟨_, _, h₂, h₃, h₄, h₅, h₆⟩ := prefix_products k
  have he : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [h₂, h₃, h₄, h₅, h₆, c, d]

private theorem start_bounds {m : ℝ} (hm : (q : ℝ) ≤ m) :
    0 < m ∧ 1 / m < 1 / 2 ∧ 0 < 1 / m^2 ∧ 1 / m^2 < 1 := by
  have hq : (q : ℝ) = 1000000000000 := by norm_num [q]
  have hpos : 0 < m := by linarith
  refine ⟨hpos, (div_lt_iff₀ hpos).mpr (by linarith), by positivity, ?_⟩
  rw [div_lt_iff₀ (sq_pos_of_pos hpos)]
  nlinarith only [show 2 ≤ m by linarith, sq_nonneg (m-2)]

/-- Bounds for a gap and its reflected copy. Only the first gap and
gap five can be shorter than one half. Gap five has longer neighbours. -/
theorem gap_template (hk : 0 < k) (i : ℕ) :
    let j := min i (2*middle k-1-i)
    0 < gap k i ∧ gap k i ≤ 1 ∧
      (j = 0 → 1/(crowd k : ℝ) < gap k i) ∧
      (j = 1 → 1 - 1/(crowd k : ℝ) ≤ gap k i) ∧
      (j ≠ 0 → j ≠ 5 → 1/2 < gap k i) ∧
      (j = 5 → 2/5 < gap k i) ∧
      (j = 4 ∨ j = 6 → 2/3 < gap k i) := by
  have hm : (q : ℝ) ≤ crowd k := Nat.cast_le.mpr (crowd_ge_q hk)
  have hq : (q : ℝ) = 1000000000000 := by norm_num [q]
  obtain ⟨hp, hinv, hs, hsmall⟩ := start_bounds hm
  have hpos : 0 < 1 / (crowd k : ℝ) := by positivity
  have hqpos : 0 < (q : ℝ) := by linarith only [hq]
  dsimp only [gap]
  rw [← Nat.cast_mul]
  generalize min i (2*middle k-1-i) = j
  rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj
  · rw [if_pos (by decide : 0 ≤ 1), (prefix_products k).1]
    have hlow : 1/(crowd k : ℝ) < ((q:ℝ)-1/(crowd k:ℝ))/(crowd k:ℝ) :=
      (div_lt_div_iff_of_pos_right hp).mpr (by linarith only [hq, hinv])
    exact ⟨hpos.trans hlow, (div_le_one hp).mpr (by linarith only [hm, hpos]),
      fun _ => hlow, by simp, by simp, by simp, by simp⟩
  · rw [if_pos (by decide : 1 ≤ 1), (prefix_products k).2.1]
    have hlow : 1 - 1/(crowd k : ℝ) ≤ ((q:ℝ)-1/(crowd k:ℝ))/(q:ℝ) := by
      apply (le_div_iff₀ hqpos).mpr
      linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ (q : ℝ) by linarith only [hq])
        hpos.le]
    exact ⟨by linarith only [hlow, hinv],
      (div_le_one hqpos).mpr (by linarith only [hpos]), by simp, fun _ => hlow,
      fun _ _ => by linarith only [hlow, hinv], by simp, by simp⟩
  · rw [if_neg (by omega : ¬ j ≤ 1)]
    obtain ⟨hlo, hhi, hhalf, hwide⟩ := product_bounds k j hj
    let a : ℝ := ↑(leftMass k j * leftMass k (j+1))
    have hal : 1250000000000 ≤ a := by unfold a; exact_mod_cast hlo
    have hau : a ≤ 2500000000000 := by unfold a; exact_mod_cast hhi
    have ha : 0 < a := by linarith
    refine ⟨div_pos (add_pos hqpos hs) ha, (div_le_one ha).mpr ?_,
      by omega, by omega, fun _ h => (lt_div_iff₀ ha).mpr ?_,
      fun _ => (lt_div_iff₀ ha).mpr ?_, fun h => (lt_div_iff₀ ha).mpr ?_⟩
    · linarith only [hal, hq, hsmall]
    · have he : a ≤ 2000000000000 := by unfold a; exact_mod_cast hhalf h
      linarith only [he, hq, hs]
    · linarith only [hau, hq, hs]
    · have he : a ≤ 1500000000000 := by unfold a; exact_mod_cast hwide h
      linarith only [he, hq, hs]

theorem gap_range (hk : 0 < k) (i : ℕ) : 0 < gap k i ∧ gap k i ≤ 1 :=
  ⟨(gap_template hk i).1, (gap_template hk i).2.1⟩

/-- Every pair of consecutive gaps spans strictly more than one radius. -/
theorem initial_two_gaps (hk : 0 < k) (i : ℕ) (hi : i+1 < 2*middle k) :
    1 < gap k i + gap k (i+1) := by
  have hm : 8 ≤ middle k := by unfold middle; omega
  obtain ⟨_, _, a₀, a₁, ah, a₅, aw⟩ := gap_template hk i
  obtain ⟨_, _, b₀, b₁, bh, b₅, bw⟩ := gap_template hk (i+1)
  by_cases h₀ : min i (2*middle k-1-i) = 0
  · linarith only [a₀ h₀, b₁ (by omega)]
  by_cases h₁ : min (i+1) (2*middle k-1-(i+1)) = 0
  · linarith only [b₀ h₁, a₁ (by omega)]
  by_cases h₅ : min i (2*middle k-1-i) = 5
  · linarith only [a₅ h₅, bw (by omega)]
  by_cases h₆ : min (i+1) (2*middle k-1-(i+1)) = 5
  · linarith only [b₅ h₆, aw (by omega)]
  linarith only [ah h₀ h₅, bh h₁ h₆]

theorem initial_strictMono (hk : 0 < k) : StrictMono (initial k) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  have hsum := Finset.sum_range_add_sum_Ico (gap k) hij'.le
  have hpos : 0 < ∑ a ∈ Finset.Ico i.val j.val, gap k a :=
    Finset.sum_pos (fun a _ => (gap_range hk a).1)
      ⟨i.val, Finset.mem_Ico.mpr ⟨le_rfl, hij'⟩⟩
  unfold initial
  rw [← hsum]
  exact lt_add_of_pos_right _ hpos

theorem initial_separated (hk : 0 < k) (i j : Fin (size k)) (h : i.val+2 ≤ j.val) :
    1 < initial k j - initial k i := by
  let a : Fin (size k) := ⟨i.val+1, by omega⟩
  let b : Fin (size k) := ⟨i.val+2, by omega⟩
  have hsize := j.isLt
  unfold size at hsize
  have h₁ := first_gap k i a rfl
  have h₂ := first_gap k a b rfl
  have h₃ := initial_two_gaps hk i.val (by omega)
  have h₄ := (initial_strictMono hk).monotone (show b ≤ j from h)
  change initial k b - initial k a = gap k (i.val+1) at h₂
  linarith only [h₁, h₂, h₃, h₄]

/-- The initial confidence graph on sites is exactly the path with self loops. -/
theorem heard_initial (hk : 0 < k) (i j : Fin (size k)) :
    j ∈ heard 1 (initial k) i ↔ j.val ≤ i.val+1 ∧ i.val ≤ j.val+1 := by
  rw [heard, Finset.mem_filter, abs_sub_le_iff, and_iff_right (Finset.mem_univ _)]
  have dir (a b : Fin (size k)) :
      initial k b - initial k a ≤ 1 ↔ b.val ≤ a.val+1 := by
    constructor
    · intro h
      by_contra! hbad
      exact (initial_separated hk a b hbad).not_le h
    · intro h
      rcases le_or_gt b.val a.val with hle | hgt
      · exact (sub_nonpos.mpr ((initial_strictMono hk).monotone hle)).trans zero_le_one
      · rw [first_gap k a b (by omega)]
        exact (gap_range hk a.val).2
  rw [dir, dir]

/-- The same adjacency test for the frozen model on the individual
labels. All agents at the same site are counted separately. -/
theorem neighbors_initial (hk : 0 < k) (a b : Fin (∑ i, weights k i)) :
    b ∈ neighbors 1 (expand (weights k) (initial k)) a ↔
      ((siteOf (weights k) b).1).val ≤ ((siteOf (weights k) a).1).val + 1 ∧
      ((siteOf (weights k) a).1).val ≤ ((siteOf (weights k) b).1).val + 1 := by
  simpa only [neighbors, heard, expand, Finset.mem_filter, Finset.mem_univ, true_and] using
    heard_initial hk (siteOf (weights k) a).1 (siteOf (weights k) b).1

/-- The mass product times each actual gap has exactly the prescribed
pressure, with the two low-pressure gaps mirrored at the far end. -/
theorem initial_mass_gap (hk : 0 < k) (i j : Fin (size k)) (h : j.val = i.val+1) :
    (weights k i : ℝ) * (weights k j : ℝ) * (initial k j - initial k i) =
      if min i.val (2*middle k-1-i.val) ≤ 1 then (q : ℝ) - 1/(crowd k : ℝ)
      else (q : ℝ) + 1/(crowd k : ℝ)^2 := by
  let a := min i.val (2*middle k-1-i.val)
  have hm : weights k i * weights k j = leftMass k a * leftMass k (a+1) := by
    unfold weights a
    by_cases hi : i.val < middle k
    · rw [min_eq_left (by omega : i.val ≤ 2*middle k-i.val),
        min_eq_left (by omega : j.val ≤ 2*middle k-j.val),
        min_eq_left (by omega : i.val ≤ 2*middle k-1-i.val), h]
    · have hj := j.isLt
      unfold size at hj
      rw [min_eq_right (by omega : 2*middle k-i.val ≤ i.val),
        min_eq_right (by omega : 2*middle k-j.val ≤ j.val),
        min_eq_right (by omega : 2*middle k-1-i.val ≤ i.val),
        show 2*middle k-j.val = 2*middle k-1-i.val by omega,
        show 2*middle k-i.val = 2*middle k-1-i.val+1 by omega, Nat.mul_comm]
  have hp : 0 < (leftMass k a : ℝ) * (leftMass k (a+1) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (left_mass_pos hk _)) (Nat.cast_pos.mpr (left_mass_pos hk _))
  rw [first_gap k i j h, ← Nat.cast_mul, hm, Nat.cast_mul]
  exact mul_div_cancel₀ _ hp.ne'

/-- Initial values of the actual cut-pressure sum in the weighted model. -/
theorem initial_pressure (hk : 0 < k) (a : Fin (2*middle k)) :
    pressure (weights k) 1 (initial k) (a.val+1) =
      if min a.val (2*middle k-1-a.val) ≤ 1 then (q : ℝ) - 1/(crowd k : ℝ)
      else (q : ℝ) + 1/(crowd k : ℝ)^2 := by
  rw [pressure_of_path (weights k) (heard_initial hk) a]
  exact initial_mass_gap hk a.castSucc a.succ rfl

theorem initial_stress (hk : 0 < k) (a : Fin (2*middle k)) :
    stress (weights k) 1 (initial k) a =
      if min a.val (2*middle k-1-a.val) ≤ 1 then (q : ℝ) - 1/(crowd k : ℝ)
      else (q : ℝ) + 1/(crowd k : ℝ)^2 :=
  initial_pressure hk a

#print axioms crowd_ge_q
#print axioms tail_product
#print axioms prefix_products
#print axioms gap_template
#print axioms gap_range
#print axioms initial_two_gaps
#print axioms initial_strictMono
#print axioms initial_separated
#print axioms heard_initial
#print axioms neighbors_initial
#print axioms initial_mass_gap
#print axioms initial_pressure
#print axioms initial_stress

end Plan
end HK.Wire
