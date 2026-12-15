import Challenge
import Counting
import Loss
import Bottleneck
import Reflection

namespace HK

variable {n : ℕ} {R : ℝ} {x : Profile n}

private theorem rank_cost (_hR : 0 < R) (s t : Finset (Fin n)) (w : ℝ)
    (h : ((s \ t).card:ℝ)*R ≤ w) :
    ((t \ s).card:ℝ)*R ≤ w + (t.card:ℝ)*R - (s.card:ℝ)*R := by
  have he : (t \ s).card + s.card = (s \ t).card + t.card := by
    have h₁ := Finset.card_sdiff_add_card_inter t s
    have h₂ := Finset.card_sdiff_add_card_inter s t
    rw [Finset.inter_comm t s] at h₁
    omega
  have he' : ((t \ s).card:ℝ) + s.card = ((s \ t).card:ℝ) + t.card := by
    exact_mod_cast he
  linarith only [h, congrArg (fun z : ℝ => z*R) he']

/-- Intervals can overlap, and the front is allowed to change labels. -/
theorem count_exceptions (hn : 0 < n) (hR : 0 < R) {T : ℕ} (ht : FirstFreeze R x T)
    {M K : ℕ} (hk : K+1 < T) (s : Finset ℕ) (hs : s ⊆ Finset.range K)
    (hm : ∀ t ∈ s, ¬ Bottleneck R (trajectory R x t) M) :
    s.card ≤ 69*n*(n + M*(M+1)) := by
  classical
  have he (t : ℕ) : ∃ a : Fin n, t < T → Front R (trajectory R x t) a := by
    by_cases hu : t < T
    · obtain ⟨a, ha⟩ := has_front hR (x := trajectory R x t) (ht.2 t hu)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨⟨0, hn⟩, fun h => (hu h).elim⟩
  choose f hf using he
  let p (t : ℕ) := trajectory R x t (f t)
  let u (t : ℕ) := travel R x (p t)
  let A (t : ℕ) := prefixSet R (trajectory R x t) (f t)
  let D : ℝ := 8*((n:ℝ)+M*((M:ℝ)+1))
  let g (t : ℕ) := D*(u t + u (t+1)) + n*u t + ((A t).card:ℝ)*R
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hD : 1 ≤ D := by
    unfold D
    linarith only [hn', show 0 ≤ (M:ℝ)*((M:ℝ)+1) by positivity]
  have hD0 : 0 < D := by linarith
  have hmono (t : ℕ) (hu : t+1 < T) : p t ≤ p (t+1) := by
    have h := hf t (by omega)
    exact (front_increases hR h).trans (next_front hR h (hf (t+1) hu))
  have hpay (t : ℕ) (hu : t ∈ Finset.range K) :
      (if t ∈ s then R else 0) ≤ g (t+1) - g t := by
    have htk := Finset.mem_range.mp hu
    have ht' : t+2 < T := by omega
    have a := hf t (by omega)
    have b := hf (t+1) (by omega)
    have c := hf (t+2) ht'
    let v := step R (trajectory R x t) (f t) - p t
    have hv : 0 ≤ v := sub_nonneg.mpr (front_increases hR a)
    have hvR : v ≤ R := by
      let y := trajectory R x t
      let i := f t
      change step R y i - y i ≤ R
      rw [sub_le_iff_le_add, step, div_le_iff₀ (degree_pos hR y i), mul_comm,
        ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro j hj
      exact sub_le_iff_le_add.mp ((mem_iff _ _ _).mp hj).1
    have hmove : p t + v ≤ p (t+1) := by
      unfold v
      rw [add_comm, sub_add_cancel]
      exact next_front hR a b
    have htr : u t + v ≤ u (t+1) :=
      travel_progress hR x t (f t) _ v hv hvR hmove
    have hl : ((A t \ A (t+1)).card:ℝ)*R ≤ (n:ℝ)*(u (t+1)-u t) := by
      have hcard : (A t \ A (t+1)).card ≤
          (neighbors R (trajectory R x t) (f t) \
            neighbors R (step R (trajectory R x t)) (f t)).card :=
        Finset.card_le_card (prefix_loss hR a b)
      refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hR.le) ?_
      refine le_trans (loss_bound hR a) ?_
      exact mul_le_mul_of_nonneg_left (show v ≤ u (t+1)-u t by linarith only [htr])
        (Nat.cast_nonneg _)
    have hcharge := rank_cost hR (A t) (A (t+1)) _ hl
    have haux : ((A (t+1) \ A t).card:ℝ)*R + D*(u (t+2) - u t) ≤ g (t+1)-g t := by
      unfold g
      linarith only [hcharge]
    apply le_trans _ haux
    have hpos : 0 ≤ ((A (t+1) \ A t).card:ℝ)*R := by positivity
    have hinc : 0 ≤ D*(u (t+2)-u t) := mul_nonneg hD0.le (sub_nonneg.mpr
      (travel_mono R x ((hmono t (by omega)).trans (hmono (t+1) ht'))))
    split
    next hmem =>
      by_cases hsub : A (t+1) ⊆ A t
      · have hfast : R ≤ D*(p (t+2)-p t) := le_of_not_gt fun hh =>
          hm t hmem (bottleneck_or_progress hR a b c M hh hsub)
        have hp : p t + R/D ≤ p (t+2) := by
          rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hD0, mul_comm]
          exact hfast
        have hr : R/D ≤ R := (div_le_iff₀ hD0).mpr (le_mul_of_one_le_right hR.le hD)
        have hpro : u t + R/D ≤ u (t+2) :=
          travel_progress hR x t (f t) _ (R/D) (by positivity) hr hp
        apply le_add_of_nonneg_of_le hpos
        rw [mul_comm, ← div_le_iff₀ hD0, le_sub_iff_add_le']
        exact hpro
      · have hne := Finset.sdiff_nonempty.mpr hsub
        have hone : (1:ℝ) ≤ (A (t+1) \ A t).card := by
          exact_mod_cast (Finset.card_pos.mpr hne)
        exact le_add_of_le_of_nonneg (le_mul_of_one_le_left hR.le hone) hinc
    next => exact add_nonneg hpos hinc
  have hsum := Finset.sum_le_sum hpay
  rw [← Finset.sum_filter, Finset.sum_range_sub g, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hs, Finset.sum_const, nsmul_eq_mul] at hsum
  have h0 : 0 ≤ g 0 := by
    have h₁ : 0 ≤ u 0 := (travel_range hR x _).1
    have h₂ : 0 ≤ u 1 := (travel_range hR x _).1
    unfold g
    positivity
  have hcard : ((A K).card:ℝ) ≤ n :=
    Nat.cast_le.mpr (by simpa using Finset.card_le_univ (A K))
  have hmax : g K ≤ (8*D + 4*n + 1)*n*R := by
    have h₁ : u K ≤ 4*n*R := (travel_range hR x _).2
    have h₂ : u (K+1) ≤ 4*n*R := (travel_range hR x _).2
    unfold g
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hD0.le,
      mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n), mul_le_mul_of_nonneg_right hcard hR.le]
  have hend := le_of_mul_le_mul_right
    (hsum.trans ((sub_le_self _ h0).trans hmax)) hR
  have hh : (s.card:ℝ) ≤ 69*(n:ℝ)*((n:ℝ)+M*((M:ℝ)+1)) := by
    have hcoef : 8*D + 4*n + 1 ≤ 69*((n:ℝ)+M*((M:ℝ)+1)) := by
      unfold D
      linarith only [hn', show 0 ≤ (M:ℝ)*((M:ℝ)+1) by positivity]
    linarith only [hend, mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg n)]
  exact_mod_cast hh

#print axioms count_exceptions

end HK
