import Challenge
import HDBudgetSize
import HDScale

/-! Consequences at a first fixed time. The total mass in the statement
is a sum over labels, so a final group of size m contributes m^2. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}

theorem small_volume_time (hn : 1 ≤ (n:ℝ)) (x : VectorProfile n d) (T : ℕ)
    (h : ∀ t, t < T → ¬ fixed 1 x t) (hm : volume (orbit 1 x T) ^ 3 ≤ (n:ℝ)^5) :
    (T:ℝ) ≤ 787457 * (n:ℝ)^3 := by
  let M := volume (orbit 1 x T)
  have hM : 0 ≤ M := volume_nn _
  have hl : Real.sqrt ((n:ℝ) * M) * M ≤ (n:ℝ)^3 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hM)]
    change M^3 ≤ (n:ℝ)^5 at hm
    linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)]
  have hs := adaptive_bound hn x T h
  dsimp only [M] at hl
  linarith only [hs,hl,pow_le_pow_right₀ hn (by decide : 1 ≤ 3)]

theorem small_loss_time (hn : 1 ≤ (n:ℝ)) (x : VectorProfile n d) (T : ℕ)
    (h : ∀ t, t < T → ¬ fixed 1 x t) (hl : volume (orbit 1 x T) - volume x ≤ n) :
    (T:ℝ) ≤ 787457 * (n:ℝ)^3 := by
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have ht : (n:ℝ) ≤ (n:ℝ)^2 := by
    simpa using pow_le_pow_right₀ hn (by decide : 1 ≤ 2)
  have hs := budget_size hn ht x T h
  have hm := pow_le_pow_left₀ (volume_nn _) (volume_small (orbit 1 x T)) 2
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  linarith only [hs,mul_le_mul_of_nonneg_left hl (sq_nonneg ((n:ℝ)^2)),
    mul_le_mul_of_nonneg_left hm hp.le,pow_le_pow_right₀ hn (by decide : 3 ≤ 5)]

theorem rescale_mass {R : ℝ} (hR : 0 < R) (x : VectorProfile n d) (i : Fin n) :
    mass (rescale R x) i = mass x i := by
  have he : block (rescale R x) i = block x i := by
    ext j
    rw [mem_block,mem_block]
    exact (smul_right_injective (EuclideanSpace ℝ (Fin d)) (inv_pos.mpr hR).ne').eq_iff
  rw [mass,mass,he]

theorem terminal_volume {R : ℝ} (hR : 0 < R) (x : VectorProfile n d) (T : ℕ)
    (h : first R x T) :
    volume (orbit 1 (rescale R x) T) = ∑ i, mass (orbit R x T) i := by
  have hs := (scale_first hR x T).mpr h
  have hf : update 1 (orbit 1 (rescale R x) T) = orbit 1 (rescale R x) T := hs.1
  rw [volume_fixed hf,scale_orbit hR]
  exact Finset.sum_congr rfl fun i _ => rescale_mass hR _ i

theorem concentration_time (hn : 0 < n) {R : ℝ} (hR : 0 < R) (x : VectorProfile n d)
    (T : ℕ) (h : first R x T) (hb : (∑ i, mass (orbit R x T) i)^3 ≤ (n:ℝ)^5) :
    (T:ℝ) ≤ 787457 * (n:ℝ)^3 := by
  rw [← terminal_volume hR x T h] at hb
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact small_volume_time hn₁ _ T ((scale_first hR x T).mpr h).2 hb

theorem small_groups_time (hn : 0 < n) {R : ℝ} (hR : 0 < R) (x : VectorProfile n d)
    (T : ℕ) (h : first R x T) (hb : ∀ i, mass (orbit R x T) i ^ 3 ≤ (n:ℝ)^2) :
    (T:ℝ) ≤ 787457 * (n:ℝ)^3 := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (mass (orbit R x T))
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨⟨0,hn⟩,Finset.mem_univ _⟩)
  apply concentration_time hn hR x T h
  have hs := Finset.sum_le_sum (s := Finset.univ) hk
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at hs
  apply (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => (mass_pos _ i).le) hs 3).trans
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (hb k) (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3)]

#print axioms small_volume_time
#print axioms small_loss_time
#print axioms terminal_volume
#print axioms concentration_time
#print axioms small_groups_time

end HK.Euclidean.HD
end
