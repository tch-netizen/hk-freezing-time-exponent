import Challenge
import Update
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
An elementary upper barrier for the gap losses of the Wedin–Hegarty
dumbbell (arXiv:1406.0769, Definition 1.1). The radius is 4 k³.
Indices 1 through k+1 are the bridge sites. Indices 0 and k+2 are heavy.
The same inequalities are propagated at both ends by reflection.
-/

namespace HK.Barrier

/-- The deficit in each bridge gap is bounded by a quadratic in its
index plus a term linear in time. The two short outer gaps are scaled
by their endpoint multiplicities before taking the deficit. -/
structure Good (k t : ℕ) (x : ℕ → ℝ) : Prop where
  left :
    0 ≤ 4*(k:ℝ)^3 - k*(x 1 - x 0) ∧
    4*(k:ℝ)^3 - k*(x 1 - x 0) ≤ 3*((k:ℝ)-1)^2 + 8*t + 4*(k:ℝ)^2
  bridge : ∀ i : ℕ, 1 ≤ i → i ≤ k →
    0 ≤ 4*(k:ℝ)^3 - (x (i+1) - x i) ∧
    4*(k:ℝ)^3 - (x (i+1) - x i) ≤ 3*(2*(i:ℝ)-k-1)^2 + 8*t
  right :
    0 ≤ 4*(k:ℝ)^3 - k*(x (k+2) - x (k+1)) ∧
    4*(k:ℝ)^3 - k*(x (k+2) - x (k+1)) ≤ 3*((k:ℝ)-1)^2 + 8*t + 4*(k:ℝ)^2

variable {k t : ℕ} {x y : ℕ → ℝ}

theorem initial (hk : 3 ≤ k) (hl : x 0 = -4*(k:ℝ)^2)
    (hm : ∀ i : ℕ, i ≤ k → x (i+1) = (i:ℝ)*(4*(k:ℝ)^3))
    (hr : x (k+2) = (k:ℝ)*(4*(k:ℝ)^3)+4*(k:ℝ)^2) :
    Good k 0 x := by
  constructor
  · rw [hl, hm 0 (by omega)]
    push_cast
    have hz : 4*(k:ℝ)^3 - k*(0*(4*(k:ℝ)^3) - -4*(k:ℝ)^2) = 0 := by ring
    rw [hz]
    exact ⟨le_rfl, by positivity⟩
  · intro i hi hik
    obtain _ | i := i
    · omega
    rw [hm (i+1) hik, hm i (by omega)]
    push_cast
    constructor <;> nlinarith only [sq_nonneg (2*((i:ℝ)+1)-k-1)]
  · rw [hr, hm k le_rfl]
    push_cast
    constructor <;> nlinarith only [sq_nonneg ((k:ℝ)-1), sq_nonneg (k:ℝ)]

#print axioms initial

/-- A is the scaled loss at one outer gap. D and E are the losses at the
first and second bridge gaps measured from that end. The update equations
are multiplied through by their positive denominators. -/
private theorem boundary {K T A D E A' D' : ℝ} (hk : 3 ≤ K)
    (ha : 0 ≤ A ∧ A ≤ 3*(K-1)^2 + 8*T + 4*K^2)
    (hd : 0 ≤ D ∧ D ≤ 3*(K-1)^2 + 8*T)
    (he : 0 ≤ E ∧ E ≤ 3*(K-3)^2 + 8*T)
    (ea : (K+1)*(K+2)*A' = (K+2)*(4*K^3) + K*(K+1)*D + K*A)
    (ed : 3*(K+2)*D' = (2*K+1)*D + (K+2)*E + 3*A) :
    (0 ≤ A' ∧ A' ≤ 3*(K-1)^2 + 8*(T+1) + 4*K^2) ∧
    (0 ≤ D' ∧ D' ≤ 3*(K-1)^2 + 8*(T+1)) := by
  have hp : 0 < K := by linarith
  have p : 0 < (K+1)*(K+2) := by positivity
  have q : 0 < 3*(K+2) := by positivity
  have a0 := ha.1
  have d0 := hd.1
  have e0 := he.1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply le_of_mul_le_mul_left _ p
    rw [mul_zero, ea]
    positivity
  · apply le_of_mul_le_mul_left _ p
    rw [ea]
    have b0 : 0 ≤ 3*(K-1)^2 + 8*T := hd.1.trans hd.2
    linarith only [mul_le_mul_of_nonneg_left hd.2 (show 0 ≤ K*(K+1) by positivity),
      mul_le_mul_of_nonneg_left ha.2 hp.le,
      mul_nonneg (show 0 ≤ K+2 by positivity) b0, p, sq_nonneg K]
  · apply le_of_mul_le_mul_left _ q
    rw [mul_zero, ed]
    positivity
  · apply le_of_mul_le_mul_left _ q
    rw [ed]
    linarith only [mul_le_mul_of_nonneg_left hd.2 (show 0 ≤ 2*K+1 by positivity),
      mul_le_mul_of_nonneg_left he.2 (show 0 ≤ K+2 by positivity), ha.2, hp]

#print axioms boundary

private theorem endStep {K T a b c d u v w : ℝ} (hk : 3 ≤ K)
    (ha : 0 ≤ 4*K^3-K*(b-a) ∧ 4*K^3-K*(b-a) ≤ 3*(K-1)^2+8*T+4*K^2)
    (hd : 0 ≤ 4*K^3-(c-b) ∧ 4*K^3-(c-b) ≤ 3*(K-1)^2+8*T)
    (he : 0 ≤ 4*K^3-(d-c) ∧ 4*K^3-(d-c) ≤ 3*(K-3)^2+8*T)
    (hu : u = (K*a+b)/(K+1)) (hv : v = (K*a+b+c)/(K+2))
    (hw : w = (b+c+d)/3) :
    (0 ≤ 4*K^3-K*(v-u) ∧ 4*K^3-K*(v-u) ≤ 3*(K-1)^2+8*(T+1)+4*K^2) ∧
    (0 ≤ 4*K^3-(w-v) ∧ 4*K^3-(w-v) ≤ 3*(K-1)^2+8*(T+1)) := by
  have h1 : K + 1 ≠ 0 := by linarith
  have h2 : K + 2 ≠ 0 := by linarith
  apply boundary hk ha hd he
  · rw [hv, hu]
    field_simp
    ring
  · rw [hw, hv]
    field_simp
    ring

#print axioms endStep

set_option maxHeartbeats 1200000 in
theorem advance (hk : 3 ≤ k) (h : Good k t x) (u : Update k x y) :
    Good k (t+1) y := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have l1 := h.bridge 1 le_rfl (by omega)
  have l2 := h.bridge 2 (by omega) (by omega)
  push_cast at l1 l2
  have L := endStep (c := x 2) (d := x 3) hk' h.left
    ⟨l1.1, by linarith only [l1.2]⟩ ⟨l2.1, by linarith only [l2.2]⟩
    u.left u.first (u.mid 1 le_rfl (by omega))
  have r1 := h.bridge k (by omega) le_rfl
  have r2 := h.bridge (k-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega), Nat.cast_one] at r2
  have rm := u.mid (k-1) (by omega) (by omega)
  rw [show k-1+2 = k+1 by omega, Nat.sub_add_cancel (by omega)] at rm
  have R := endStep (T := t) (a := -x (k+2)) (b := -x (k+1))
    (c := -x k) (d := -x (k-1)) (u := -y (k+2)) (v := -y (k+1)) (w := -y k)
    hk' (by constructor <;> linarith only [h.right.1, h.right.2])
    (by constructor <;> linarith only [r1.1, r1.2])
    (by constructor <;> linarith only [r2.1, r2.2])
    (by rw [u.right]; ring) (by rw [u.last]; ring) (by rw [rm]; ring)
  constructor
  · push_cast
    exact L.1
  · intro i hi hik
    by_cases hfirst : i = 1
    · subst i
      push_cast
      exact ⟨L.2.1, by linarith only [L.2.2]⟩
    by_cases hlast : i = k
    · subst i
      push_cast
      constructor <;> linarith only [R.2.1, R.2.2]
    -- Away from both ends the barrier itself satisfies the three-term average.
    obtain _ | i := i
    · omega
    have a := h.bridge i (by omega) (by omega)
    have b := h.bridge (i+1) (by omega) (by omega)
    have c := h.bridge (i+2) (by omega) (by omega)
    rw [u.mid (i+1) (by omega) (by omega), u.mid i (by omega) (by omega)]
    push_cast at b c ⊢
    constructor
    · linarith only [a.1, b.1, c.1]
    · linarith only [a.2, b.2, c.2]
  · push_cast
    constructor <;> linarith only [R.1.1, R.1.2]

#print axioms advance

private theorem endGeom {K T a b : ℝ} (hk : 3 ≤ K) (ht : 8*T ≤ (K-1)^2)
    (ha : 0 ≤ 4*K^3-K*a ∧ 4*K^3-K*a ≤ 3*(K-1)^2+8*T+4*K^2)
    (hb : 0 ≤ 4*K^3-b ∧ 4*K^3-b ≤ 4*(K-1)^2) :
    0 < a ∧ a ≤ 4*K^3 ∧ 4*K^3 < a+b := by
  have hp : 0 < K := by linarith
  have hs : 4*K^3 < a+b := by
    apply lt_of_mul_lt_mul_left _ hp.le
    -- The spare distance after multiplying by K is at least 4*(K-1).
    linarith only [hk, ht, ha.2, mul_le_mul_of_nonneg_left hb.2 hp.le]
  have hpos : 0 < a := by linarith only [hs, hb.1]
  exact ⟨hpos, by linarith only [ha.1,
    mul_le_mul_of_nonneg_right (show 1 ≤ K by linarith) hpos.le], hs⟩

#print axioms endGeom

set_option maxHeartbeats 800000 in
/-- Up to this time, all adjacent sites interact and every pair two sites
apart is strictly outside the closed confidence interval. -/
theorem geom (hk : 3 ≤ k) (h : Good k t x) (ht : 8*t ≤ (k-1)^2) :
    (∀ i : ℕ, i ≤ k+1 → x i < x (i+1) ∧ x (i+1)-x i ≤ 4*(k:ℝ)^3) ∧
    (∀ i : ℕ, i ≤ k → 4*(k:ℝ)^3 < x (i+2)-x i) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have ht' : 8*(t:ℝ) ≤ ((k:ℝ)-1)^2 := by
    have hh : ((8*t : ℕ) : ℝ) ≤ (((k-1)^2 : ℕ) : ℝ) := by exact_mod_cast ht
    simpa [Nat.cast_sub (show 1 ≤ k by omega)] using hh
  have loss (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
      0 ≤ 4*(k:ℝ)^3-(x (i+1)-x i) ∧
      4*(k:ℝ)^3-(x (i+1)-x i) ≤ 4*((k:ℝ)-1)^2 := by
    have h1 : (1:ℝ) ≤ i := by exact_mod_cast hi
    have h2 : (i:ℝ) ≤ k := by exact_mod_cast hik
    refine ⟨(h.bridge i hi hik).1, ?_⟩
    linarith only [(h.bridge i hi hik).2, ht',
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have large (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
      4*(k:ℝ)^3 < 2*(x (i+1)-x i) := by
    linarith only [(loss i hi hik).2, hk', sq_nonneg (k:ℝ),
      mul_nonneg (sub_nonneg.mpr hk') (sq_nonneg (k:ℝ))]
  have L := endGeom hk' ht' h.left (loss 1 le_rfl (by omega))
  have R := endGeom hk' ht' h.right (loss k (by omega) le_rfl)
  constructor
  · intro i hi
    by_cases hl : i = 0
    · subst i
      exact ⟨sub_pos.mp L.1, L.2.1⟩
    by_cases hr : i = k+1
    · subst i
      exact ⟨sub_pos.mp R.1, R.2.1⟩
    refine ⟨?_, sub_nonneg.mp (loss i (by omega) (by omega)).1⟩
    linarith only [large i (by omega) (by omega), show 0 ≤ 4*(k:ℝ)^3 by positivity]
  · intro i hi
    by_cases hl : i = 0
    · subst i
      linarith only [L.2.2]
    by_cases hr : i = k
    · subst i
      linarith only [R.2.2]
    linarith only [large i (by omega) hi, large (i+1) (by omega) (by omega)]

#print axioms geom

end HK.Barrier
