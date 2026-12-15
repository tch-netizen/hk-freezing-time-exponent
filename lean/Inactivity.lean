import Challenge
import Front

namespace HK

/-- An inactive opinion is separated by more than R from all other
opinions. The next round preserves that separation on both sides. -/
theorem active_back {n : ℕ} {R : ℝ} {x : Profile n} {a : Fin n}
    (hR : 0 < R) (h : Active R (step R x) a) : Active R x a := by
  by_contra ha
  obtain ⟨b, hb, hne⟩ := h
  have hnew := (mem_iff _ _ _).mp hb
  rw [inactive_step hR ha] at hnew
  have hleft (j : Fin n) (hj : x j < x a) : x j < x a - R := by
    by_contra! hle
    exact ha ⟨j, (mem_iff _ _ _).mpr ⟨by linarith, by linarith⟩, hj.ne⟩
  have hright (j : Fin n) (hj : x a < x j) : x a + R < x j := by
    by_contra! hle
    exact ha ⟨j, (mem_iff _ _ _).mpr ⟨by linarith, by linarith⟩, hj.ne'⟩
  rcases lt_trichotomy (x b) (x a) with hba | hba | hba
  · have hgap := hleft b hba
    have hmean : step R x b < x a - R := by
      rw [step, div_lt_iff₀ (degree_pos hR x b), mul_comm,
        ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_lt_sum_of_nonempty ⟨b, self_mem hR x b⟩
      intro j hj
      exact hleft j (by linarith only [hgap, ((mem_iff _ _ _).mp hj).1])
    linarith only [hmean, hnew.2]
  · exact hne (by simp only [step, neighbors, hba])
  · have hgap := hright b hba
    have hmean : x a + R < step R x b := by
      rw [step, lt_div_iff₀ (degree_pos hR x b), mul_comm,
        ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_lt_sum_of_nonempty ⟨b, self_mem hR x b⟩
      intro j hj
      exact hright j (by linarith only [hgap, ((mem_iff _ _ _).mp hj).2])
    linarith only [hmean, hnew.1]

#print axioms active_back

end HK
