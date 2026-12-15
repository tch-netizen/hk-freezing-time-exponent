import Challenge
import Exponent
import Solution
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Scalar HK on a coordinate line of Euclidean space.
Each label is retained, including when two initial vectors agree.
-/

noncomputable section
namespace HK.Euclidean

abbrev VectorProfile (n d : ℕ) := Fin n → EuclideanSpace ℝ (Fin d)

variable {n d : ℕ}

/-- The closed Euclidean ball selects labels from the entire population. -/
def listeners (R : ℝ) (x : VectorProfile n d) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => ‖x j - x i‖ ≤ R

/-- Synchronous arithmetic averaging of the selected vectors. -/
def update (R : ℝ) (x : VectorProfile n d) : VectorProfile n d :=
  fun i => ((listeners R x i).card : ℝ)⁻¹ • ∑ j ∈ listeners R x i, x j

def orbit (R : ℝ) (x : VectorProfile n d) : ℕ → VectorProfile n d
  | 0 => x
  | t + 1 => update R (orbit R x t)

def fixed (R : ℝ) (x : VectorProfile n d) (t : ℕ) : Prop :=
  orbit R x (t+1) = orbit R x t

def first (R : ℝ) (x : VectorProfile n d) (T : ℕ) : Prop :=
  fixed R x T ∧ ∀ t : ℕ, t < T → ¬ fixed R x t

theorem listeners_pos {R : ℝ} (hR : 0 < R) (x : VectorProfile n d) (i : Fin n) :
    0 < (listeners R x i).card := by
  exact Finset.card_pos.mpr ⟨i, by simp [listeners, hR.le]⟩

/-- Give each scalar opinion a coordinate-axis vector, scaled by s. -/
def embed (a : Fin d) (s : ℝ) (x : HK.Profile n) : VectorProfile n d :=
  fun i => x i • (s • EuclideanSpace.single a (1 : ℝ))

theorem axis_distance (a : Fin d) {s : ℝ} (hs : 0 < s) (u v : ℝ) :
    ‖u • (s • EuclideanSpace.single a (1 : ℝ)) -
      v • (s • EuclideanSpace.single a (1 : ℝ))‖ = s * |u - v| := by
  rw [← sub_smul, norm_smul, norm_smul, EuclideanSpace.norm_single, norm_one,
    mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, mul_comm]

theorem embed_injective (a : Fin d) {s : ℝ} (hs : 0 < s) :
    Function.Injective (embed (n := n) a s) := by
  intro x y h
  funext i
  have hzero : s * |x i - y i| = 0 := by
    rw [← axis_distance a hs]
    change ‖embed a s x i - embed a s y i‖ = 0
    rw [h, sub_self, norm_zero]
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hs.ne'))

theorem listeners_embed (a : Fin d) {s : ℝ} (hs : 0 < s)
    (R : ℝ) (x : HK.Profile n) (i : Fin n) :
    listeners (s*R) (embed a s x) i = HK.neighbors R x i := by
  ext j
  simp only [listeners, HK.neighbors, Finset.mem_filter, Finset.mem_univ,
    true_and, embed, axis_distance a hs]
  exact ⟨fun h => le_of_mul_le_mul_left h hs,
    fun h => mul_le_mul_of_nonneg_left h hs.le⟩

theorem update_embed (a : Fin d) {s : ℝ} (hs : 0 < s) (R : ℝ) (x : HK.Profile n) :
    update (s*R) (embed a s x) = embed a s (HK.step R x) := by
  funext i
  rw [update, listeners_embed a hs]
  unfold embed HK.step
  rw [← Finset.sum_smul, smul_smul, div_eq_mul_inv, mul_comm]

theorem orbit_embed (a : Fin d) {s : ℝ} (hs : 0 < s)
    (R : ℝ) (x : HK.Profile n) (t : ℕ) :
    orbit (s*R) (embed a s x) t = embed a s (HK.trajectory R x t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit, ih, update_embed a hs, HK.trajectory]

theorem fixed_embed (a : Fin d) {s : ℝ} (hs : 0 < s)
    (R : ℝ) (x : HK.Profile n) (t : ℕ) :
    fixed (s*R) (embed a s x) t ↔ HK.FrozenAt R x t := by
  rw [fixed, orbit_embed a hs, orbit_embed a hs, HK.FrozenAt, (embed_injective a hs).eq_iff]

theorem first_embed (a : Fin d) {s : ℝ} (hs : 0 < s)
    (R : ℝ) (x : HK.Profile n) (T : ℕ) :
    first (s*R) (embed a s x) T ↔ HK.FirstFreeze R x T := by
  simp only [first, HK.FirstFreeze, fixed_embed a hs]

/-- The constants are independent of both dimension and listening radius. -/
theorem cubic_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, 0 < n → N₀ ≤ n →
      ∀ d : ℕ, 0 < d → ∀ ρ : ℝ, 0 < ρ → ∃ y : VectorProfile n d, ∃ T : ℕ,
        first ρ y T ∧ c * (n : ℝ)^3 ≤ (T : ℝ) := by
  obtain ⟨c, hc, N₀, hslow⟩ := HK.theta_cubic.1
  refine ⟨c, hc, N₀, ?_⟩
  intro n hn hN d hd ρ hρ
  obtain ⟨R, hR, x, T, ht, hbound⟩ := hslow n hn hN
  let a : Fin d := ⟨0, hd⟩
  refine ⟨embed a (ρ/R) x, T, ?_, hbound⟩
  have he := (first_embed a (div_pos hρ hR) R x T).mpr ht
  rwa [div_mul_cancel₀ _ hR.ne'] at he

#print axioms listeners_pos
#print axioms axis_distance
#print axioms embed_injective
#print axioms listeners_embed
#print axioms update_embed
#print axioms orbit_embed
#print axioms fixed_embed
#print axioms first_embed
#print axioms cubic_lower

end HK.Euclidean
end
