import Challenge
import Plan
import RowFormula

/-! Index convention and paired rows of the weighted plan. -/

namespace HK.Wire.Plan

/-- Any extra contact belongs to one of the first `r` designated
positions on its own side of the centre. -/
def OnlySkips (k r : ℕ) (x : Fin (size k) → ℝ) : Prop :=
  ∀ a b : Fin (size k), b.val = a.val+2 → b ∈ heard 1 x a →
    ∃ u < r, a.val = 7+2*pads k+4*u ∨ 2*middle k-b.val = 7+2*pads k+4*u

theorem OnlySkips.mono {k r s : ℕ} {x : Fin (size k) → ℝ}
    (h : OnlySkips k r x) (hrs : r ≤ s) : OnlySkips k s x := by
  intro a b hab he
  obtain ⟨u, hu, hh⟩ := h a b hab he
  exact ⟨u, hu.trans_le hrs, hh⟩

#print axioms OnlySkips.mono

/-- Exact data for the two rows at a contact between unit masses.
The same description works on the full chain and the reflecting half. -/
structure PairRows {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin (n+1) → ℝ) (f g : Fin n) : Prop where
  next : g.val = f.val+1
  lo : 7 ≤ f.val
  hi : g.val+4 ≤ n
  left : ∀ j, K f j = if j = f then (c:ℝ)+1 else if j = g then 1 else 0
  right : ∀ j, K g j = if j = f then 1 else if j = g then (c:ℝ)+1 else 0
  vL : v f.castSucc = 1/((c:ℝ)+d+2)
  vM : v f.succ = 1/((c:ℝ)*((c:ℝ)+2))
  vR : v g.succ = 1/((c:ℝ)+d+2)

end HK.Wire.Plan
