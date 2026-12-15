import Challenge
import Operator
import Mathlib.Tactic.FieldSimp

/-! Entries of the one-step pressure operator. Index tests use natural
numbers, so a missing neighbour at either endpoint contributes no entry. -/

namespace HK.Wire

variable {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {v : Fin (n+1) → ℝ}
variable {a b c d : ℝ}

private theorem val_left (i : Fin n) : i.castSucc.val = i.val := rfl

theorem laplace_entry (v : Fin (n+1) → ℝ) (i j : Fin n) :
    laplace v i j =
      if j.val+1 = i.val then -v i.castSucc else
      if j = i then v i.castSucc + v i.succ else
      if j.val = i.val+1 then -v i.succ else 0 := by
  rw [laplace, Matrix.of_apply]
  simp only [incidence, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Fin.ext_iff, val_left, Fin.val_succ]
  split_ifs <;> first | omega | ring1

#print axioms laplace_entry

theorem operator_ordinary (v : Fin (n+1) → ℝ) (i : Fin n)
    (hk : ∀ l, K i l = if l = i then a else 0) (j : Fin n) :
    operator K v i j =
      if j.val+1 = i.val then a*v i.castSucc else
      if j = i then 1-a*v i.castSucc-a*v i.succ else
      if j.val = i.val+1 then a*v i.succ else 0 := by
  rw [operator, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
  simp only [hk, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [laplace_entry, Fin.ext_iff]
  split_ifs <;> first | omega | ring1

#print axioms operator_ordinary

private theorem two_row (v : Fin (n+1) → ℝ) (i f g : Fin n) (hfg : g.val = f.val+1)
    (hk : ∀ l, K i l = if l = f then a else if l = g then b else 0) (j : Fin n) :
    operator K v i j =
      (if i = j then 1 else 0) - (a*laplace v f j + b*laplace v g j) := by
  have he (l : Fin n) :
      K i l = (if l = f then a else 0) + (if l = g then b else 0) := by
    rw [hk]
    split_ifs <;> first | omega | ring1
  rw [operator, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
  simp only [he, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Left row of a switched section. Its four potential columns, in
increasing order, are the predecessor of f, f, g and the successor of g. -/
theorem operator_pair_left (f g : Fin n) (hfg : g.val = f.val+1)
    (hc : 0 < c) (hd : 0 < d)
    (hk : ∀ l, K f l = if l = f then c+1 else if l = g then 1 else 0)
    (hL : v f.castSucc = 1/(c+d+2)) (hM : v f.succ = 1/(c*(c+2)))
    (hR : v g.succ = 1/(c+d+2)) (j : Fin n) :
    operator K v f j =
      if j.val+1 = f.val then (c+1)/(c+d+2) else
      if j = f then 1-(c+1)/(c+d+2)-1/(c+2) else
      if j = g then 1/(c+2)-1/(c+d+2) else
      if j.val = g.val+1 then 1/(c+d+2) else 0 := by
  have hmid : c*(1/(c*(c+2))) = 1/(c+2) := by field_simp
  have hout : (c+1)*(1/(c+d+2)) = (c+1)/(c+d+2) := by field_simp
  rw [two_row v f f g hfg hk j, laplace_entry, laplace_entry,
    show g.castSucc = f.succ from Fin.ext hfg, hL, hM, hR]
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | linarith only [hmid, hout]

#print axioms operator_pair_left

/-- The right row has the four coefficients in reverse order. -/
theorem operator_pair_right (f g : Fin n) (hfg : g.val = f.val+1)
    (hc : 0 < c) (hd : 0 < d)
    (hk : ∀ l, K g l = if l = f then 1 else if l = g then c+1 else 0)
    (hL : v f.castSucc = 1/(c+d+2)) (hM : v f.succ = 1/(c*(c+2)))
    (hR : v g.succ = 1/(c+d+2)) (j : Fin n) :
    operator K v g j =
      if j.val+1 = f.val then 1/(c+d+2) else
      if j = f then 1/(c+2)-1/(c+d+2) else
      if j = g then 1-(c+1)/(c+d+2)-1/(c+2) else
      if j.val = g.val+1 then (c+1)/(c+d+2) else 0 := by
  have hmid : c*(1/(c*(c+2))) = 1/(c+2) := by field_simp
  have hout : (c+1)*(1/(c+d+2)) = (c+1)/(c+d+2) := by field_simp
  rw [two_row v g f g hfg hk j, laplace_entry, laplace_entry,
    show g.castSucc = f.succ from Fin.ext hfg, hL, hM, hR]
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | linarith only [hmid, hout]

#print axioms operator_pair_right

end HK.Wire
