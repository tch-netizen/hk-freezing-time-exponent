import Challenge

namespace HK.Barrier

/-- Equations of one simultaneous averaging round on the dumbbell sites.
The two endpoint sites each represent k agents. -/
structure Update (k : ℕ) (x y : ℕ → ℝ) : Prop where
  left : y 0 = ((k:ℝ) * x 0 + x 1) / ((k:ℝ) + 1)
  first : y 1 = ((k:ℝ) * x 0 + x 1 + x 2) / ((k:ℝ) + 2)
  mid : ∀ i : ℕ, 1 ≤ i → i < k →
    y (i+1) = (x i + x (i+1) + x (i+2)) / 3
  last : y (k+1) = (x k + x (k+1) + (k:ℝ) * x (k+2)) / ((k:ℝ) + 2)
  right : y (k+2) = (x (k+1) + (k:ℝ) * x (k+2)) / ((k:ℝ) + 1)

end HK.Barrier
