import Challenge
import HDRadial

/-! A gap more than one unit wide in a projection can never be crossed.
No assumption on the initial diameter or persistence of graph components. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


theorem empty_strip (p : Fin n → ℝ) (i : Fin n) :
    ∃ a : ℝ, p i ≤ a ∧ a ≤ p i + (n : ℝ) ∧ ∀ j, p j ≤ a ∨ a + 1 < p j := by
  by_contra h
  let below := fun k : ℕ => Finset.univ.filter fun j => p j ≤ p i + (k : ℝ)
  have mem (j : Fin n) (k : ℕ) : j ∈ below k ↔ p j ≤ p i + (k : ℝ) := by
    simp [below]
  have many (k : ℕ) (hk : k ≤ n) : k < (below k).card := by
    induction k with
    | zero => exact Finset.card_pos.mpr ⟨i, (mem i 0).mpr (by simp)⟩
    | succ k ih =>
      have hi := ih (Nat.le_of_succ_le hk)
      have hlt : (below k).card < (below (k+1)).card := by
        apply Finset.card_lt_card
        refine ⟨fun j hj => (mem j _).mpr ?_, fun hr => h ?_⟩
        · rw [Nat.cast_succ]
          linarith [(mem j _).mp hj]
        refine ⟨p i + k, le_add_of_nonneg_right (Nat.cast_nonneg _),
          add_le_add_left (Nat.cast_le.mpr (Nat.le_of_succ_le hk)) _, fun j => ?_⟩
        apply or_iff_not_imp_right.mpr
        intro hj
        apply (mem j _).mp
        apply hr
        rw [mem, Nat.cast_succ, ← add_assoc]
        exact le_of_not_gt hj
      exact Nat.lt_of_le_of_lt hi hlt
  have hcard : (below n).card ≤ n := by simpa using Finset.card_le_univ (below n)
  exact (not_lt_of_ge hcard) (many n le_rfl)

variable {u : EuclideanSpace ℝ (Fin d)} {a : ℝ} {x : VectorProfile n d}

theorem projected_edge (hu : ‖u‖ ≤ 1) {i j : Fin n} (h : j ∈ listeners 1 x i) :
    ⟪u, x i⟫ ≤ ⟪u, x j⟫ + 1 := by
  have hw := (inner_upper u (x i - x j)).trans
    (mul_le_mul hu (mem_row.mp h) (norm_nonneg _) zero_le_one)
  rw [inner_sub_right] at hw
  linarith only [hw]

theorem projected_mean (u : EuclideanSpace ℝ (Fin d)) (x : VectorProfile n d) (i : Fin n) :
    deg x i * ⟪u, update 1 x i⟫ = ∑ j ∈ listeners 1 x i, ⟪u, x j⟫ := by
  rw [← real_inner_smul_right, row_update, inner_sum]

theorem keep_sides (hu : ‖u‖ ≤ 1) (h : ∀ j, ⟪u, x j⟫ ≤ a ∨ a+1 < ⟪u, x j⟫)
    (i : Fin n) : (⟪u, x i⟫ ≤ a → ⟪u, update 1 x i⟫ ≤ a) ∧
      (a+1 < ⟪u, x i⟫ → a+1 < ⟪u, update 1 x i⟫) := by
  constructor
  · intro hi
    apply le_of_mul_le_mul_left _ (deg_pos x i)
    rw [projected_mean]
    calc
      _ ≤ ∑ _j ∈ listeners 1 x i, a := by
        refine Finset.sum_le_sum fun j hj => (h j).resolve_right ?_
        exact not_lt_of_ge ((projected_edge hu (mem_symm.mp hj)).trans
          (add_le_add_right hi 1))
      _ = deg x i * a := by simp [deg]
  · intro hi
    apply lt_of_mul_lt_mul_left _ (deg_pos x i).le
    rw [projected_mean]
    calc
      _ = ∑ _j ∈ listeners 1 x i, (a+1) := by simp [deg, mul_add]
      _ < _ := by
        refine Finset.sum_lt_sum_of_nonempty ⟨i,self_in x i⟩
          fun j hj => (h j).resolve_left ?_
        linarith only [hi, projected_edge hu hj]

theorem gap_orbit (hu : ‖u‖ ≤ 1) (h : ∀ j, ⟪u, x j⟫ ≤ a ∨ a+1 < ⟪u, x j⟫)
    (t : ℕ) (i : Fin n) :
    (⟪u, x i⟫ ≤ a → ⟪u, orbit 1 x t i⟫ ≤ a) ∧
    (a+1 < ⟪u, x i⟫ → a+1 < ⟪u, orbit 1 x t i⟫) := by
  induction t generalizing i with
  | zero => exact ⟨id,id⟩
  | succ t ih =>
    have hs := keep_sides (x := orbit 1 x t) (a := a) hu
      (fun j => (h j).imp (ih j).1 (ih j).2) i
    exact ⟨fun hi => hs.1 ((ih i).1 hi), fun hi => hs.2 ((ih i).2 hi)⟩

theorem displacement (x : VectorProfile n d) (t : ℕ) (i : Fin n) :
    ‖orbit 1 x t i - x i‖ ≤ (n : ℝ) := by
  let u := radial 0 (orbit 1 x t i - x i)
  obtain ⟨a,hi,ha,h⟩ := empty_strip (fun j => ⟪u, x j⟫) i
  have ht := (gap_orbit (radial_le 0 _) h t i).1 hi
  have he : ⟪u, orbit 1 x t i - x i⟫ = ‖orbit 1 x t i - x i‖ := unit_self _
  rw [inner_sub_right] at he
  linarith only [ht,ha,he]

theorem pair_span (x : VectorProfile n d) (t : ℕ) (i j : Fin n) :
    ‖x i - x j‖ - ‖orbit 1 x t i - orbit 1 x t j‖ ≤ 2 * (n : ℝ) := by
  have h₁ := dist_triangle (x i) (orbit 1 x t i) (x j)
  have h₂ := dist_triangle (orbit 1 x t i) (orbit 1 x t j) (x j)
  rw [dist_comm (x i) (orbit 1 x t i)] at h₁
  simp only [dist_eq_norm] at h₁ h₂
  linarith only [h₁,h₂,displacement x t i,displacement x t j]

#print axioms empty_strip
#print axioms gap_orbit
#print axioms displacement
#print axioms pair_span

end HK.Euclidean.HD
end
