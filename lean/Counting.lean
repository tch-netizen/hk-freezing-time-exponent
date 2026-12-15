import Challenge
import Progress
import Space
import Finite

namespace HK

variable {n : ℕ} {R : ℝ} {x : Profile n}

/-- Count any selection of two-round intervals before the first fixed time.
They may overlap. Only the selected middle rounds need a mass bound. -/
theorem count_light (hn : 0 < n) (hR : 0 < R) {T : ℕ} (ht : FirstFreeze R x T)
    {M K : ℕ} (hk : K+1 < T) (s : Finset ℕ) (hs : s ⊆ Finset.range K)
    (hm : ∀ t ∈ s, ∀ b : Fin n, Front R (trajectory R x (t+1)) b →
      mass (trajectory R x (t+1)) b ≤ M) :
    s.card ≤ 64*n*(n + M*(M+1)) := by
  classical
  have he (t : ℕ) : ∃ a : Fin n, t < T → Front R (trajectory R x t) a := by
    by_cases hu : t < T
    · obtain ⟨a, ha⟩ := has_front hR (x := trajectory R x t) (ht.2 t hu)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨⟨0, hn⟩, fun h => (hu h).elim⟩
  choose f hf using he
  let p (t : ℕ) := trajectory R x t (f t)
  let u (t : ℕ) := travel R x (p t)
  let g (t : ℕ) := u t + u (t+1)
  let D : ℝ := 8*((n:ℝ)+M*((M:ℝ)+1))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hD : 1 ≤ D := by
    unfold D
    linarith only [hn', show 0 ≤ (M:ℝ)*((M:ℝ)+1) by positivity]
  have hD0 : 0 < D := by linarith
  have hmono (t : ℕ) (hu : t+1 < T) : u t ≤ u (t+1) := by
    have h := hf t (by omega)
    apply travel_mono
    exact (front_increases hR h).trans (next_front hR h (hf (t+1) hu))
  have hpay (t : ℕ) (hu : t ∈ Finset.range K) :
      (if t ∈ s then R / D else 0) ≤ g (t+1) - g t := by
    have htk := Finset.mem_range.mp hu
    have ht' : t+2 < T := by omega
    have heq : g (t+1) - g t = u (t+2) - u t := by unfold g; ring
    rw [heq]
    split
    next hmem =>
      have a := hf t (by omega)
      have b := hf (t+1) (by omega)
      have c := hf (t+2) ht'
      have hmove : R ≤ D * (p (t+2) - p t) :=
        two_round_progress hR a b c (hm t hmem _ b)
      have hp : p t + R/D ≤ p (t+2) := by
        rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hD0, mul_comm]
        exact hmove
      have hr : R / D ≤ R := (div_le_iff₀ hD0).mpr (le_mul_of_one_le_right hR.le hD)
      rw [le_sub_iff_add_le', show u t = travel R x (trajectory R x t (f t)) by rfl]
      exact travel_progress hR x t (f t) (p (t+2)) (R/D) (by positivity) hr hp
    next => exact sub_nonneg.mpr ((hmono t (by omega)).trans (hmono (t+1) ht'))
  have hsum := Finset.sum_le_sum hpay
  rw [← Finset.sum_filter, Finset.sum_range_sub g, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hs, Finset.sum_const, nsmul_eq_mul] at hsum
  have hg : g K - g 0 ≤ 8*n*R := by
    unfold g u
    linarith only [(travel_range hR x (p 0)).1, (travel_range hR x (p 1)).1,
      (travel_range hR x (p K)).2, (travel_range hR x (p (K+1))).2]
  have hbound := hsum.trans hg
  rw [← mul_div_assoc, div_le_iff₀ hD0] at hbound
  have hh : (s.card:ℝ) ≤ 64*(n:ℝ)*((n:ℝ)+M*((M:ℝ)+1)) := by
    apply le_of_mul_le_mul_right _ hR
    unfold D at hbound
    linarith only [hbound]
  exact_mod_cast hh

/-- A uniform time estimate in terms of active left-end multiplicity. -/
theorem time_by_mass (hn : 0 < n) (hR : 0 < R) {T M : ℕ} (ht : FirstFreeze R x T)
    (hm : ∀ t : ℕ, 0 < t → t+1 < T → ∀ b : Fin n, Front R (trajectory R x t) b →
      mass (trajectory R x t) b ≤ M) :
    T ≤ 64*n*(n + M*(M+1))+2 := by
  by_cases hs : T ≤ 2
  · omega
  have h := count_light hn hR ht (M := M) (K := T-2) (by omega)
    (Finset.range (T-2)) (Finset.Subset.refl _) (by
      intro t ht'
      have := Finset.mem_range.mp ht'
      exact hm (t+1) (by omega) (by omega))
  rw [Finset.card_range] at h
  omega

/-- A cubic bound valid for all profiles and all positive radii. -/
theorem cubic (hn : 0 < n) (hR : 0 < R) (x : Profile n) :
    ∃ T : ℕ, FirstFreeze R x T ∧ T ≤ 194*n^3 := by
  obtain ⟨T, ht, _⟩ := first_by hR x
  refine ⟨T, ht, le_trans (time_by_mass hn hR ht (M := n) ?_) ?_⟩
  · intro t _ _ b _
    unfold mass
    simpa using Finset.card_le_univ
      (Finset.univ.filter fun j => trajectory R x t j = trajectory R x t b)
  · have hs : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
    have hone : 1 ≤ n^3 := Nat.one_le_pow 3 n hn
    nlinarith only [hs, hone]

#print axioms count_light
#print axioms time_by_mass
#print axioms cubic

end HK
