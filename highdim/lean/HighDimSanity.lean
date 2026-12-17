import Challenge
import HighDimChallenge

/-!
Compatibility tests for the proposed statements. Only the published line
embedding, scalar results and their consequences in dimension one are used.
-/

namespace HK.Euclidean.Sanity

/-- Check the entire lower-bound proposition by direct type conversion. -/
theorem lower_type : UniformCubicLower := @HK.Euclidean.cubic_lower

/-- The first time of every rescaled line input is the scalar first time. -/
theorem axis_time {n d : ℕ} (a : Fin d) (R s : ℝ) (hs : 0 < s)
    (x : HK.Profile n) (T : ℕ) :
    first (s * R) (embed a s x) T ↔ HK.FirstFreeze R x T :=
  first_embed a hs R x T

/-- In dimension one, the line covers the entire input space. -/
theorem axis_covers_one {n : ℕ} (y : VectorProfile n 1) :
    embed 0 1 (fun i => y i 0) = y := by
  funext i
  ext j
  rw [Subsingleton.elim j (0 : Fin 1)]
  simp [embed, EuclideanSpace.single_apply]

private theorem unit_axis_time {n : ℕ} (R : ℝ) (x : HK.Profile n) (T : ℕ) :
    first R (embed (0 : Fin 1) 1 x) T ↔ HK.FirstFreeze R x T := by
  simpa only [one_mul] using axis_time (0 : Fin 1) R 1 one_pos x T

private theorem coordinate_time {n : ℕ} (R : ℝ) (y : VectorProfile n 1) (T : ℕ) :
    first R y T ↔ HK.FirstFreeze R (fun i => y i 0) T := by
  rw [← unit_axis_time, axis_covers_one]

/-- The published coefficient works for every one-dimensional vector profile. -/
theorem scalar_bound : CubicBound 1 194 := by
  intro n hn R hR y
  obtain ⟨T, ht, hb⟩ := HK.theta_cubic.2 n hn R hR (fun i => y i 0)
  refine ⟨T, (coordinate_time R y T).mpr ht, ?_⟩
  exact_mod_cast hb

/-- Check all three exponent clauses, including the order of the size quantifiers. -/
theorem scalar_exponent : HK.Euclidean.GrowthExponent 1 3 := by
  obtain ⟨hfin, hup, hlo⟩ := HK.exact_cubic.1
  refine ⟨Nat.zero_lt_one, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨B, hB⟩ := hfin n hn
    refine ⟨B, ?_⟩
    intro R hR y
    obtain ⟨T, ht, hb⟩ := hB R hR (fun i => y i 0)
    exact ⟨T, (coordinate_time R y T).mpr ht, hb⟩
  · intro δ hδ
    obtain ⟨N, hN⟩ := hup δ hδ
    refine ⟨N, ?_⟩
    intro n hn hnN R hR y
    obtain ⟨T, ht, hb⟩ := hN n hn hnN R hR (fun i => y i 0)
    exact ⟨T, (coordinate_time R y T).mpr ht, hb⟩
  · intro δ hδ
    obtain ⟨N, hN⟩ := hlo δ hδ
    refine ⟨N, ?_⟩
    intro n hn hnN
    obtain ⟨R, hR, x, T, ht, hb⟩ := hN n hn hnN
    exact ⟨R, hR, embed 0 1 x, T, (unit_axis_time R x T).mpr ht, hb⟩

#print axioms lower_type
#print axioms axis_time
#print axioms axis_covers_one
#print axioms unit_axis_time
#print axioms coordinate_time
#print axioms scalar_bound
#print axioms scalar_exponent

end HK.Euclidean.Sanity
