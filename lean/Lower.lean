import Challenge
import Exponent
import Finite
import Delay

namespace HK

/-- Explicit delay for every population of at least ten agents. -/
theorem lower_all_sizes (n : ℕ) (hn : 10 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ ∃ x₀ : Profile n, ∃ T : ℕ,
      FirstFreeze R x₀ T ∧ (n-6)^2 < 72*T := by
  let k := (n-1)/3
  have hk : 3 ≤ k := by unfold k; omega
  have hsize : 3*k+1 ≤ n := by unfold k; omega
  have hc : n-6 ≤ 3*(k-1) := by unfold k; omega
  have hp : 0 < k := by omega
  have hR : 0 < 4*(k:ℝ)^3 := by positivity
  obtain ⟨x₀, hd⟩ := Barrier.delay hk hsize
  obtain ⟨T, ht, _⟩ := first_by hR x₀
  refine ⟨_, hR, x₀, T, ht, ?_⟩
  have hT : (k-1)^2 < 8*T := lt_of_not_ge fun h => hd T h ht.1
  calc
    (n-6)^2 ≤ (3*(k-1))^2 := Nat.pow_le_pow_left hc 2
    _ = 9*(k-1)^2 := by rw [mul_pow]; rfl
    _ < 72*T := by omega

/-- Constant-factor quadratic lower bound with no imported HK result. -/
theorem quadratic_lower : QuadraticLower := by
  refine ⟨1/100, by norm_num, 40, ?_⟩
  intro n _ hn
  obtain ⟨R, hR, x₀, T, ht, htime⟩ := lower_all_sizes n (by omega)
  refine ⟨R, hR, x₀, T, ht, ?_⟩
  have hn' : (40:ℝ) ≤ n := by exact_mod_cast hn
  have ht' : ((n:ℝ)-6)^2 < 72*(T:ℝ) := by
    have h : (((n-6)^2 : ℕ) : ℝ) < ((72*T : ℕ) : ℝ) := by exact_mod_cast htime
    push_cast [Nat.cast_sub (show 6 ≤ n by omega)] at h
    exact h
  nlinarith only [ht', sq_nonneg ((n:ℝ)-40), hn']

#print axioms lower_all_sizes
#print axioms quadratic_lower

end HK
