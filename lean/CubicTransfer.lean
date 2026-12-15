import Challenge
import Padding
import Counting
import Exponent

/-! These reductions assume a family of slow instances.
The population sizes in the family need only satisfy a linear upper bound. -/

namespace HK

private theorem cubic_coeff {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → C ≤ (n : ℝ) ^ δ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (C ^ δ⁻¹)
  refine ⟨M, fun n hn => ?_⟩
  calc
    C = (C ^ δ⁻¹) ^ δ := (Real.rpow_inv_rpow hC.le hδ.ne').symm
    _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _)
      (hM.le.trans (Nat.cast_le.mpr hn)) hδ.le

private theorem rpow_cube (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by
  simpa using (Real.rpow_natCast x 3)

/-- The verified cubic estimate absorbs its coefficient for every
positive slack, uniformly over radii and profiles. -/
theorem cubic_exponent_upper : ExponentUpper 3 := by
  intro δ hδ
  obtain ⟨M, hM⟩ := cubic_coeff (show (0 : ℝ) < 194 by norm_num) hδ
  refine ⟨M, ?_⟩
  intro n hn hsize R hR x
  obtain ⟨T, ht, htime⟩ := cubic hn hR x
  refine ⟨T, ht, ?_⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    (T : ℝ) ≤ 194 * (n : ℝ)^3 := by exact_mod_cast htime
    _ ≤ (n : ℝ)^δ * (n : ℝ)^3 :=
      mul_le_mul_of_nonneg_right (hM n hsize) (by positivity)
    _ = (n : ℝ) ^ ((3 : ℝ) + δ) := by
      rw [Real.rpow_add hn', rpow_cube, mul_comm]

/-- Take k = N / A and pad the chosen instance to N agents. The first
freezing time of the larger instance retains a uniform cubic lower bound. -/
theorem cubic_lower_transfer {A B K : ℕ} (ha : 0 < A)
    (h : ∀ k : ℕ, K ≤ k → 0 < k → ∃ n : ℕ, 0 < n ∧ n ≤ A*k ∧
      ∃ R : ℝ, 0 < R ∧ ∃ x : Profile n, ∀ t : ℕ, B*t ≤ k^3 → ¬ FrozenAt R x t) :
    ∀ N : ℕ, A*(K+1) ≤ N →
      ∃ R : ℝ, 0 < R ∧ ∃ y : Profile N, ∃ T : ℕ,
        FirstFreeze R y T ∧ N^3 ≤ ((2*A)^3*B)*T := by
  intro N hN
  let k := N / A
  have hk : K+1 ≤ k := (Nat.le_div_iff_mul_le ha).mpr (by rwa [Nat.mul_comm])
  have hfits : A*k ≤ N := Nat.mul_div_le N A
  have hscale : N ≤ (2*A)*k := by
    have hA : A ≤ A*k := Nat.le_mul_of_pos_right A (by omega)
    have he : N % A + A*k = N := Nat.mod_add_div N A
    rw [Nat.mul_assoc]
    have := Nat.mod_lt N ha
    omega
  obtain ⟨n, hn, hnk, R, hR, x, hx⟩ := h k (by omega) (by omega)
  obtain ⟨T, ht, _⟩ := cubic hn hR x
  have hslow : k^3 < B*T := lt_of_not_ge fun hle => hx T hle ht.1
  obtain ⟨y, hy⟩ := pad_first hn (hnk.trans hfits) hR ht
  refine ⟨R, hR, y, T, hy, ?_⟩
  calc
    N^3 ≤ ((2*A)*k)^3 := Nat.pow_le_pow_left hscale 3
    _ = (2*A)^3 * k^3 := mul_pow _ _ _
    _ ≤ (2*A)^3 * (B*T) := Nat.mul_le_mul_left _ hslow.le
    _ = ((2*A)^3*B)*T := (Nat.mul_assoc _ _ _).symm

/-- Conditional reduction. A cubic delay at every sufficiently large
family index would settle the growth exponent and refute the quadratic bound. -/
theorem cubic_transfer {A B K : ℕ} (ha : 0 < A) (hb : 0 < B)
    (h : ∀ k : ℕ, K ≤ k → 0 < k → ∃ n : ℕ, 0 < n ∧ n ≤ A*k ∧
      ∃ R : ℝ, 0 < R ∧ ∃ x : Profile n, ∀ t : ℕ, B*t ≤ k^3 → ¬ FrozenAt R x t) :
    GrowthExponent 3 ∧ ¬ Statement := by
  let D := (2*A)^3*B
  have hD : 0 < D := by unfold D; positivity
  have lower := cubic_lower_transfer ha h
  constructor
  · refine ⟨finite_worst_case, cubic_exponent_upper, ?_⟩
    intro δ hδ
    obtain ⟨M, hM⟩ := cubic_coeff (Nat.cast_pos.mpr hD) hδ
    refine ⟨max (A*(K+1)) M, ?_⟩
    intro N hn hN
    obtain ⟨R, hR, y, T, ht, hlow⟩ := lower N (max_le_iff.mp hN).1
    refine ⟨R, hR, y, T, ht, ?_⟩
    have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
    rw [Real.rpow_sub hn', rpow_cube, div_le_iff₀ (Real.rpow_pos_of_pos hn' δ), mul_comm]
    calc
      (N : ℝ)^3 ≤ (D : ℝ)*T := by exact_mod_cast hlow
      _ ≤ (N : ℝ)^δ * T :=
        mul_le_mul_of_nonneg_right (hM N (max_le_iff.mp hN).2) (Nat.cast_nonneg _)
  · rintro ⟨C, _, hquad⟩
    let N := A*(K+1) + D*C + 1
    have hn : 0 < N := by unfold N; omega
    have hbig : D*C < N := by unfold N; omega
    obtain ⟨R, hR, y, T, ht, hlow⟩ := lower N (by unfold N; omega)
    obtain ⟨t, htime, hfix⟩ := hquad N hn R hR y
    have hmin : T ≤ t := le_of_not_gt fun hlt => ht.2 t hlt hfix
    apply (lt_irrefl (N^3))
    calc
      N^3 ≤ D*T := hlow
      _ ≤ D*(C*N^2) := Nat.mul_le_mul_left _ (hmin.trans htime)
      _ = (D*C)*N^2 := (Nat.mul_assoc _ _ _).symm
      _ < N*N^2 := Nat.mul_lt_mul_of_pos_right hbig (by positivity)
      _ = N^3 := by ring

#print axioms cubic_exponent_upper
#print axioms cubic_lower_transfer
#print axioms cubic_transfer

end HK
