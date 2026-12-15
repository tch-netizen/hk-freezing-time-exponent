import Challenge
import Front
import Spread
import Drift
import Inactivity

namespace HK

variable {n : ℕ} {R : ℝ} {x : Profile n} {a b c : Fin n}

theorem next_front (hR : 0 < R) (ha : Front R x a) (hb : Front R (step R x) b) :
    step R x a ≤ step R x b :=
  front_mono hR ha b (ha.2 b (active_back hR hb.1))

private theorem tied_neighbors (R : ℝ) (x : Profile n) (a b : Fin n) (h : x a = x b) :
    neighbors R x a = neighbors R x b := by simp [neighbors, h]

/-- The mass charged is that of the middle round. In particular, a large
old neighbourhood alone does not suffice to give a slow pair of rounds. -/
theorem two_round_progress (hR : 0 < R) (ha : Front R x a)
    (hb : Front R (step R x) b) (hc : Front R (step R (step R x)) c)
    {M : ℕ} (hm : mass (step R x) b ≤ M) :
    R ≤ 8*((n:ℝ) + M*((M:ℝ)+1)) * (step R (step R x) c - x a) := by
  let y := step R x
  let z := step R y
  let D : ℝ := 8*((n:ℝ) + M*((M:ℝ)+1))
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt a.isLt)
  have hDn : 8*(n:ℝ) ≤ D := by
    unfold D
    linarith only [show 0 ≤ (M:ℝ)*((M:ℝ)+1) by positivity]
  have h₁ : x a ≤ y a := front_increases hR ha
  have h₂ : y a ≤ y b := next_front hR ha hb
  have h₃ : y b ≤ z b := front_increases hR hb
  have h₄ : z b ≤ z c := next_front hR hb hc
  have htot : 0 ≤ z c - x a := sub_nonneg.mpr (h₁.trans (h₂.trans (h₃.trans h₄)))
  change R ≤ D * (z c - x a)
  have hfast : 8*(n:ℝ)*(z c - x a) ≤ D*(z c - x a) :=
    mul_le_mul_of_nonneg_right hDn htot
  by_cases hs : (n:ℝ)*(y a - x a) < R/2
  case neg =>
    apply le_trans _ hfast
    linarith only [hR, hs, mul_le_mul_of_nonneg_left (h₂.trans (h₃.trans h₄)) hn.le]
  have hs' : y a - x a < R/2 := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
    nlinarith only [hs, mul_le_mul_of_nonneg_right hn1 (sub_nonneg.mpr h₁)]
  rcases h₂.eq_or_lt with heq | hlt
  · let k : ℝ := (neighbors R x a).card
    have hk : 0 < k := degree_pos hR x a
    have hkn : k ≤ (n:ℝ) := by
      unfold k
      exact Nat.cast_le.mpr (by simpa using Finset.card_le_univ (neighbors R x a))
    have hd : 0 ≤ R / (4*k) := by positivity
    have hg (j : Fin n) (hj : y b < y j) : R / (4*k) ≤ y j - y b := by
      rw [← heq, div_le_iff₀ (by positivity : 0 < 4*k), mul_comm]
      exact front_gap_local hR ha hs' j (heq.trans_lt hj)
    have hdif : z b - y b ≤ z c - x a :=
      sub_le_sub h₄ (h₁.trans heq.le)
    by_cases hmany : 2 * mass y b ≤ (neighbors R y b).card
    · have hh : R / (4*k) ≤ 2 * (z b - y b) :=
        front_drift_many hR hb _ hd hg hmany
      apply le_trans _ hfast
      rw [div_le_iff₀ (by positivity : 0 < 4*k)] at hh
      linarith only [hh, mul_le_mul_of_nonneg_left hdif hk.le,
        mul_le_mul_of_nonneg_right hkn htot]
    · have hcarr : neighbors R x a ⊆ neighbors R y b := by
        rw [← tied_neighbors R y a b heq]
        exact carry hR ha (hs.trans (by linarith))
      have hkM : k ≤ 2*(M:ℝ) := by
        have hcard := Finset.card_le_card hcarr
        have hn' : (neighbors R x a).card ≤ 2*M := by
          change mass y b ≤ M at hm
          omega
        unfold k
        exact_mod_cast hn'
      have hh : R / (4*k) ≤ ((mass y b:ℝ)+1) * (z b - y b) :=
        front_drift hR hb _ hd hg
      rw [div_le_iff₀ (by positivity : 0 < 4*k)] at hh
      have hmass : (mass y b:ℝ)+1 ≤ (M:ℝ)+1 :=
        add_le_add_right (Nat.cast_le.mpr hm) _
      have hfac : 4*k*((mass y b:ℝ)+1) ≤ D := by
        unfold D
        have hp := mul_le_mul hkM hmass (by positivity) (by positivity)
        linarith only [hp, hn]
      calc
        R ≤ _ := hh
        _ = 4*k*((mass y b:ℝ)+1)*(z b-y b) := by ring
        _ ≤ _ := mul_le_mul hfac hdif (sub_nonneg.mpr h₃) (by unfold D; positivity)
  · apply le_trans _ hfast
    have hh : R ≤ 2*(n:ℝ)*(y b-y a) := front_gap hR ha hs' b hlt
    linarith only [hR, hh,
      mul_le_mul_of_nonneg_left (sub_le_sub (h₃.trans h₄) h₁) hn.le]

#print axioms next_front
#print axioms two_round_progress

end HK
