import Challenge
import Flow

noncomputable section
namespace HK.Wire

variable {n : ℕ}

/-- Change in flux at a site, with absent cuts assigned zero. -/
def divergence (F : Fin n → ℝ) (j : Fin (n+1)) : ℝ :=
  ∑ i, incidence j i * F i

theorem divergence_inside (F : Fin n → ℝ) (a b : Fin n) (he : a.succ = b.castSucc) :
    divergence F a.succ = F b - F a := by
  have h (i : Fin n) : i.castSucc = a.succ ↔ i = b := by
    rw [he]
    exact ⟨fun h => Fin.ext (congrArg (@Fin.val (n+1)) h), by rintro rfl; rfl⟩
  simp [divergence, incidence, sub_mul, Finset.sum_sub_distrib, h, ite_mul]

theorem divergence_const (j : Fin (n+1)) (hj : j.val ≠ 0) (hj' : j.val < n) :
    divergence (fun _ => 1) j = 0 := by
  let a : Fin n := ⟨j.val-1, by omega⟩
  let b : Fin n := ⟨j.val,hj'⟩
  have ha : a.succ = j := Fin.ext (Nat.sub_add_cancel (by omega : 1 ≤ j.val))
  have hb : b.castSucc = j := Fin.ext rfl
  have h := divergence_inside (fun _ => 1) a b (ha.trans hb.symm)
  rwa [ha, sub_self] at h

theorem laplace_apply (v : Fin (n+1) → ℝ) (F : Fin n → ℝ) (a : Fin n) :
    (∑ b, laplace v a b * F b) =
      v a.castSucc * divergence F a.castSucc - v a.succ * divergence F a.succ := by
  simp only [laplace, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  change (∑ j, incidence j a * (v j * divergence F j)) = _
  simp [incidence, sub_mul, ite_mul, Finset.sum_sub_distrib]

theorem operator_apply (K : Matrix (Fin n) (Fin n) ℝ) (v : Fin (n+1) → ℝ)
    (F : Fin n → ℝ) (a : Fin n) :
    (∑ b, operator K v a b * F b) =
    F a - ∑ l, K a l * (v l.castSucc * divergence F l.castSucc -
      v l.succ * divergence F l.succ) := by
  simp only [operator, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  congr 1
  simp_rw [← laplace_apply]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem operator_row_sum (K : Matrix (Fin n) (Fin n) ℝ) (v : Fin (n+1) → ℝ)
    (h₀ : v 0 = 0) (hₙ : v (Fin.last n) = 0) (a : Fin n) :
    (∑ b, operator K v a b) = 1 := by
  have hzero (j : Fin (n+1)) : v j * divergence (fun _ => 1) j = 0 := by
    by_cases hl : j.val = 0
    · rw [show j = 0 from Fin.ext hl, h₀, zero_mul]
    by_cases hr : j.val = n
    · rw [show j = Fin.last n from Fin.ext hr, hₙ, zero_mul]
    rw [divergence_const _ hl (by omega), mul_zero]
  simpa only [hzero, mul_one, sub_self, mul_zero, Finset.sum_const_zero, sub_zero] using
    operator_apply K v (fun _ => 1) a

theorem operator_invariant {K : Matrix (Fin n) (Fin n) ℝ}
    (v : Fin (n+1) → ℝ) (w : Fin n → ℝ) (h₀ : v 0 = 0)
    (hₙ : v (Fin.last n) = 0) (h : ∀ j, (∑ i, w i * K i j) = 1) (b : Fin n) :
    (∑ a, w a * operator K v a b) = w b := by
  have hz : (∑ j, laplace v j b) = 0 := by
    have hn := operator_row_sum (1 : Matrix (Fin n) (Fin n) ℝ) v h₀ hₙ b
    simp only [operator, one_mul, Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.one_apply,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at hn
    have he (j : Fin n) : laplace v j b = laplace v b j :=
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M b j) (weighted_laplace_symm v)
    exact (Finset.sum_congr rfl (fun j _ => he j)).trans (by linarith)
  simp only [operator, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h, one_mul]
  rw [hz, sub_zero]

/-- Any coordinate having constant mobility times divergence on all cuts
used in a row is harmonic for that row. -/
theorem operator_harmonic (K : Matrix (Fin n) (Fin n) ℝ) (v : Fin (n+1) → ℝ)
    (z : Fin n → ℝ) (a : Fin n)
    (h : ∀ j, K a j ≠ 0 → v j.castSucc * divergence z j.castSucc =
      v j.succ * divergence z j.succ) :
    (∑ b, operator K v a b * z b) = z a := by
  rw [operator_apply, sub_eq_self]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : K a j = 0
  · rw [hj,zero_mul]
  · rw [h j hj, sub_self, mul_zero]

#print axioms divergence_inside
#print axioms divergence_const
#print axioms laplace_apply
#print axioms operator_apply
#print axioms operator_row_sum
#print axioms operator_invariant
#print axioms operator_harmonic

end HK.Wire
end
