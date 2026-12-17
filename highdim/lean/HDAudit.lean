import Challenge
import HighDimChallenge
import HighDimSanity
import HDResult
import HDCompactTime
import HDWakeTime

/-! Check the public types with all arguments explicit, and compare
the model against the labelled synchronous vector mean. -/
open HK.Euclidean

example : Subquartic = (∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
    ∀ d : ℕ, 0 < d → ∀ n : ℕ, 0 < n → ∀ R : ℝ, 0 < R →
    ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
    ∃ T : ℕ, (orbit R x (T+1) = orbit R x T ∧
      ∀ t : ℕ, t < T → ¬ orbit R x (t+1) = orbit R x t) ∧
      (T:ℝ) ≤ C * Real.rpow (n:ℝ) (4 - ε)) := rfl

example {n d : ℕ} (R : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    listeners R x i = Finset.univ.filter (fun j => ‖x j - x i‖ ≤ R) := rfl

example {n d : ℕ} (R : ℝ) (x : VectorProfile n d) (i : Fin n) :
    update R x i =
      ((listeners R x i).card : ℝ)⁻¹ • ∑ j ∈ listeners R x i, x j := rfl

example {n d : ℕ} (R : ℝ) (x : VectorProfile n d) : orbit R x 0 = x := rfl
example {n d : ℕ} (R : ℝ) (x : VectorProfile n d) (t : ℕ) :
    orbit R x (t+1) = update R (orbit R x t) := rfl

example : HK.Euclidean.Subquartic := @HK.Euclidean.subquartic
example : HK.Euclidean.UniformCubicLower := @HK.Euclidean.cubic_lower
example : HK.Euclidean.UniformCubicLower ∧ HK.Euclidean.Subquartic :=
  @HK.Euclidean.freezing_bounds

example : ∀ d n : ℕ, 0 < n → ∀ R : ℝ, 0 < R →
    ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
    ∃ T : ℕ, (orbit R x (T+1) = orbit R x T ∧
      ∀ t : ℕ, t < T → ¬ orbit R x (t+1) = orbit R x t) ∧
      (T:ℝ) ≤ 116816 * Real.rpow (n:ℝ) (7/2) := @HK.Euclidean.seven_halves

example : ∀ {n d : ℕ}, 0 < n → ∀ {R : ℝ}, 0 < R →
    ∀ x : Fin n → EuclideanSpace ℝ (Fin d), ∃ T : ℕ, first R x T ∧
      let M := ∑ i, HK.Euclidean.HD.mass (orbit R x T) i
      (T:ℝ) ≤ n + 116815 * Real.sqrt ((n:ℝ) * M) * M :=
  @HK.Euclidean.terminal_bound

example : ∀ {n d : ℕ}, 0 < n → ∀ {R : ℝ}, 0 < R →
    ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
    ∀ z : EuclideanSpace ℝ (Fin d), (∀ i, ‖x i-z‖^2 ≤ (n:ℝ)*R^2) →
    ∃ T : ℕ, first R x T ∧ (T:ℝ) ≤ 633*(n:ℝ)^3 :=
  @HK.Euclidean.HD.ball_first

#print axioms HK.Euclidean.subquartic
#print axioms HK.Euclidean.seven_halves
#print axioms HK.Euclidean.terminal_bound
#print axioms HK.Euclidean.freezing_bounds
#print axioms HK.Euclidean.HD.concentration_time
#print axioms HK.Euclidean.HD.small_groups_time
#print axioms HK.Euclidean.HD.ball_first
#print axioms HK.Euclidean.HD.wake_time
#print axioms HK.Euclidean.cubic_lower
#print axioms HK.theta_cubic
#print axioms HK.exact_cubic
