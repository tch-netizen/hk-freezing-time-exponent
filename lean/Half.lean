import Challenge
import Flow
import Operator
import Window
import Contact
import PlanReflection

/-! Transfer the full pressure evolution to a prefix ending at a fixed
site. The discarded term is exactly the contribution of the moving
left endpoint. A last tentative update still uses the old stiffness. -/

noncomputable section
namespace HK.Wire

variable {n l : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {v : Fin (n+1) → ℝ}

def halfGap (h : l ≤ n) (i : Fin l) : Fin n := i.castLE h

def halfSite (h : l ≤ n) (j : Fin (l+1)) : Fin (n+1) := j.castLE (Nat.succ_le_succ h)

def halfEnd (h : l ≤ n) : Fin (n+1) := halfSite h (Fin.last l)

def halfMobility (h : l ≤ n) (v : Fin (n+1) → ℝ) (j : Fin (l+1)) : ℝ :=
  if j.val = 0 ∨ j.val = l then 0 else v (halfSite h j)

def halfOperator (h : l ≤ n) (K : Matrix (Fin n) (Fin n) ℝ) (v : Fin (n+1) → ℝ) :=
  operator (K.submatrix (halfGap h) (halfGap h)) (halfMobility h v)

theorem halfGap_injective (h : l ≤ n) : Function.Injective (halfGap h) :=
  fun _ _ he => Fin.ext (congrArg (@Fin.val n) he)

theorem halfMobility_ends (h : l ≤ n) (v : Fin (n+1) → ℝ) :
    halfMobility h v 0 = 0 ∧ halfMobility h v (Fin.last l) = 0 := by
  simp [halfMobility]

theorem halfMobility_inside (h : l ≤ n) (v : Fin (n+1) → ℝ) (j : Fin (l+1))
    (hj : j.val ≠ 0) (hj' : j.val < l) : halfMobility h v j = v (halfSite h j) :=
  if_neg (not_or.mpr ⟨hj,hj'.ne⟩)

private theorem sum_half (h : l ≤ n) (f : Fin n → ℝ)
    (hout : ∀ j, j ∉ Set.range (halfGap h) → f j = 0) :
    (∑ j, f j) = ∑ j, f (halfGap h j) := by
  have hi : Finset.univ.image (halfGap h) ⊆ Finset.univ := Finset.subset_univ _
  have he := Finset.sum_subset hi (f := f)
    (fun j _ hj => hout j (by simpa [Set.mem_range] using hj))
  rw [Finset.sum_image (fun _ _ _ _ hij => halfGap_injective h hij)] at he
  exact he.symm

theorem half_row_sum (h : l ≤ n) (K : Matrix (Fin n) (Fin n) ℝ) (v : Fin (n+1) → ℝ)
    (i : Fin l) : (∑ j, halfOperator h K v i j) = 1 :=
  operator_row_sum _ _ (halfMobility_ends h v).1 (halfMobility_ends h v).2 i

/-- If no stiffness row on the left crosses the cut, the weighted
column identity restricts to the same half as the operator. -/
theorem half_invariant (h : l ≤ n) (v : Fin (n+1) → ℝ) (W : Fin n → ℝ)
    (hsym : ∀ i j, K i j = K j i)
    (hclosed : ∀ i j, j ∉ Set.range (halfGap h) → K (halfGap h i) j = 0)
    (hcol : ∀ b, (∑ a, W a * K a b) = 1) (b : Fin l) :
    (∑ a, W (halfGap h a) * halfOperator h K v a b) = W (halfGap h b) := by
  refine operator_invariant (K := K.submatrix (halfGap h) (halfGap h))
    (halfMobility h v) (fun a => W (halfGap h a)) (halfMobility_ends h v).1
    (halfMobility_ends h v).2 ?_ b
  intro j
  have he := sum_half h (fun a => W a * K a (halfGap h j))
    (fun a ha => by dsimp only; rw [hsym, hclosed j a ha, mul_zero])
  exact he.symm.trans (hcol _)

private theorem divergence_left (F : Fin n → ℝ) (a : Fin n) (ha : a.val = 0) :
    divergence F 0 = F a := by
  have h (i : Fin n) : i.castSucc = 0 ↔ i = a :=
    ⟨fun hi => Fin.ext ((congrArg (@Fin.val (n+1)) hi).trans ha.symm),
      by rintro rfl; exact Fin.ext ha⟩
  simp [divergence, incidence, h, ite_mul]

private theorem divergence_half (h : l ≤ n) (F : Fin n → ℝ) (j : Fin (l+1))
    (hj : j.val ≠ 0) (hj' : j.val < l) :
    divergence F (halfSite h j) = divergence (fun i => F (halfGap h i)) j := by
  let a : Fin l := ⟨j.val-1, by omega⟩
  let b : Fin l := ⟨j.val, hj'⟩
  have ha : a.succ = j := Fin.ext (Nat.sub_add_cancel (by omega : 1 ≤ j.val))
  have hab : a.succ = b.castSucc := ha
  have he : (halfGap h a).succ = (halfGap h b).castSucc :=
    congrArg (halfSite h) hab
  rw [← ha]
  exact (divergence_inside F _ _ he).trans
    (divergence_inside (fun i => F (halfGap h i)) _ _ hab).symm

variable [NeZero l]

private theorem half_flux (h : l ≤ n) (F : Fin n → ℝ)
    (hc : v (halfEnd h) * divergence F (halfEnd h) = 0) (j : Fin (l+1)) :
    v (halfSite h j) * divergence F (halfSite h j) =
      halfMobility h v j * divergence (fun i => F (halfGap h i)) j +
        (if j.val = 0 then v 0 * F (halfGap h 0) else 0) := by
  by_cases hj : j.val = 0
  · rw [if_pos hj, show j = 0 from Fin.ext hj, (halfMobility_ends h v).1,
      zero_mul, zero_add, show halfSite h 0 = 0 from rfl,
      divergence_left F (halfGap h 0) rfl]
  rw [if_neg hj, add_zero]
  by_cases hend : j.val = l
  · rw [show j = Fin.last l from Fin.ext hend, (halfMobility_ends h v).2, zero_mul]
    exact hc
  · have hj' : j.val < l := by omega
    rw [halfMobility_inside h v j hj hj', divergence_half h F j hj hj']

/-- The full update differs from the reflecting update by an explicit
load. Only the single interior endpoint velocity is required to vanish. -/
theorem half_operator_eq (h : l ≤ n) (F : Fin n → ℝ)
    (hclosed : ∀ i j, j ∉ Set.range (halfGap h) → K (halfGap h i) j = 0)
    (hc : v (halfEnd h) * divergence F (halfEnd h) = 0) (i : Fin l) :
    (∑ j, operator K v (halfGap h i) j * F j) =
      (∑ j, halfOperator h K v i j * F (halfGap h j)) -
        K (halfGap h i) (halfGap h 0) * (v 0 * F (halfGap h 0)) := by
  let f (j : Fin n) := K (halfGap h i) j *
    (v j.castSucc * divergence F j.castSucc - v j.succ * divergence F j.succ)
  have hsum := sum_half h f (fun j hj => by simp [f, hclosed i j hj])
  unfold halfOperator
  rw [operator_apply, operator_apply _ _ (fun j => F (halfGap h j)), hsum, sub_sub]
  congr 1
  have lone : (∑ j : Fin l, if j = 0 then K (halfGap h i) (halfGap h j) *
      (v 0 * F (halfGap h 0)) else 0) =
      K (halfGap h i) (halfGap h 0) * (v 0 * F (halfGap h 0)) := by simp
  rw [← lone, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  have hl := half_flux h F hc j.castSucc
  have hr := half_flux h F hc j.succ
  rw [show (halfGap h j).castSucc = halfSite h j.castSucc from rfl,
    show (halfGap h j).succ = halfSite h j.succ from rfl, hl, hr,
    Matrix.submatrix_apply]
  have hz : j.castSucc.val = 0 ↔ j = 0 := ⟨fun hj => Fin.ext hj, by rintro rfl; rfl⟩
  rw [if_neg (by exact Nat.succ_ne_zero _ : j.succ.val ≠ 0), add_zero]
  simp only [hz]
  split <;> ring

theorem half_operator_le (h : l ≤ n) (F : Fin n → ℝ)
    (hclosed : ∀ i j, j ∉ Set.range (halfGap h) → K (halfGap h i) j = 0)
    (hc : v (halfEnd h) * divergence F (halfEnd h) = 0)
    (hK : ∀ i, 0 ≤ K (halfGap h i) (halfGap h 0)) (hv : 0 ≤ v 0)
    (hF : 0 ≤ F (halfGap h 0)) (i : Fin l) :
    (∑ j, operator K v (halfGap h i) j * F j) ≤
      ∑ j, halfOperator h K v i j * F (halfGap h j) := by
  rw [half_operator_eq h F hclosed hc]
  exact sub_le_self _ (mul_nonneg (hK i) (mul_nonneg hv hF))

/-- Symmetry of the full vector is sufficient for the centre condition.
For actual trajectories the centre velocity gives the same fact directly. -/
theorem half_divergence_centre (h : l ≤ n) (hn : n = 2*l) (F : Fin n → ℝ)
    (hsym : ∀ i, F i.rev = F i) : divergence F (halfEnd h) = 0 := by
  have hl : 0 < l := NeZero.pos l
  let a : Fin n := ⟨l-1, by omega⟩
  have ha : a.succ = halfEnd h := Fin.ext (Nat.sub_add_cancel hl)
  have hb : a.rev.castSucc = halfEnd h := by
    apply Fin.ext
    change a.rev.val = l
    rw [Fin.val_rev]
    change n - (l-1+1) = l
    omega
  rw [← ha, divergence_inside F a a.rev (ha.trans hb.symm), hsym, sub_self]

variable {w : Fin (n+1) → ℕ} {x : Fin (n+1) → ℝ} {R : ℝ}

/-- A fixed centre and a nonnegative left pressure suffice at the current
state. The graph at the next state is unrestricted. -/
theorem predicted_half (h : l ≤ n) (hw : ∀ i, 0 < w i) (hR : 0 < R) {s : ℕ}
    (he : stiffness w R (evolve w R x s) = K)
    (hv : mobility w R (evolve w R x s) = v)
    (hclosed : ∀ i j, j ∉ Set.range (halfGap h) → K (halfGap h i) j = 0)
    (hc : evolve w R x (s+1) (halfEnd h) - evolve w R x s (halfEnd h) = 0)
    (hl : 0 ≤ stress w R (evolve w R x s) (halfGap h 0)) (i : Fin l) :
    predicted K w R x (s+1) (halfGap h i) ≤
      ∑ j, halfOperator h K v i j * predicted K w R x s (halfGap h j) := by
  rw [predicted_step hw hR he hv]
  apply half_operator_le h _ hclosed
  · have hf : predicted K w R x s = stress w R (evolve w R x s) :=
      funext (predicted_true he)
    rw [hf, ← hv]
    exact (velocity_incidence hw hR (evolve w R x s) (halfEnd h)).symm.trans hc
  · rw [← he]
    exact fun j => stiffness_nonneg w R _ _ _
  · rw [← hv]
    unfold mobility
    exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
  · rw [predicted_true he]
    exact hl

#print axioms halfGap_injective
#print axioms halfMobility_ends
#print axioms halfMobility_inside
#print axioms half_row_sum
#print axioms half_invariant
#print axioms half_operator_eq
#print axioms half_operator_le
#print axioms half_divergence_centre
#print axioms predicted_half

namespace Plan

variable {k : ℕ}

omit [NeZero l] in
/-- The left gaps are indexed by `Fin l`, where callers may choose
`l = N+1` to use the stage excess estimate. -/
theorem half_length (hl : l = middle k) : l ≤ 2*middle k := by omega

private theorem evolve_restart (u s : ℕ) :
    evolve w R (evolve w R x u) s = evolve w R x (u+s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [evolve, ih, ← Nat.add_assoc]
    symm
    rw [evolve]

/-- On a stage starting at any time `u`, use the actual centre velocity
of the plan. The old-graph assumption stops strictly before time `t`. -/
theorem predicted_half_stage
    {K : Matrix (Fin (2*middle k)) (Fin (2*middle k)) ℝ} {v : Fin (size k) → ℝ}
    (hk : 0 < k) (hR : 0 < R) (hl : l = middle k) (u t : ℕ)
    (hold : ∀ s, s < t →
      stiffness (weights k) R (evolve (weights k) R (initial k) (u+s)) = K ∧
      mobility (weights k) R (evolve (weights k) R (initial k) (u+s)) = v)
    (hclosed : ∀ i j, j ∉ Set.range (halfGap (half_length hl)) →
      K (halfGap (half_length hl) i) j = 0)
    (hleft : ∀ s, s < t → 0 ≤ stress (weights k) R
      (evolve (weights k) R (initial k) (u+s)) (halfGap (half_length hl) 0)) :
    let F := predicted K (weights k) R (evolve (weights k) R (initial k) u)
    let e := halfGap (half_length hl)
    ∀ s, s < t → ∀ i, F (s+1) (e i) ≤
      ∑ j, halfOperator (half_length hl) K v i j * F s (e j) := by
  intro F e s hs i
  have he : halfEnd (half_length hl) = centre k := Fin.ext hl
  refine predicted_half (half_length hl) (weights_pos hk) hR ?_ ?_ hclosed ?_ ?_ i
  · rw [evolve_restart]
    exact (hold s hs).1
  · rw [evolve_restart]
    exact (hold s hs).2
  · rw [evolve_restart, evolve_restart, he, ← Nat.add_assoc]
    exact centre_velocity hk hR (u+s)
  · rw [evolve_restart]
    exact hleft s hs

#print axioms half_length
#print axioms predicted_half_stage

end Plan

end HK.Wire
end
