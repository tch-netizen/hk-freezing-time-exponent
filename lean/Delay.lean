import Challenge
import Fibers
import Barrier
import Lift

namespace HK.Barrier

/-- At each eligible round a real, labelled trajectory has the required
site geometry. The extra label, if occupied, is separated from the chain. -/
private theorem realize {k n : ℕ} (hk : 3 ≤ k) (p : Fin n → ℕ)
    (hf : ∀ i : ℕ, i ≤ k+2 → (Finset.univ.filter fun j => p j = i).card =
      (if i = 0 ∨ i = k+2 then k else 1))
    (hp : ∀ j : Fin n, p j ≤ k+3) (x : ℕ → ℝ) (hg : Good k 0 x)
    (hfar : ∀ i : ℕ, k+2 < i → 4*(k:ℝ)^3 < x i - x (k+2))
    (t : ℕ) (ht : 8*t ≤ (k-1)^2) :
    ∃ z : ℕ → ℝ, Good k t z ∧ (∀ i : ℕ, k+2 < i → 4*(k:ℝ)^3 < z i - z (k+2)) ∧
      trajectory (4*(k:ℝ)^3) (fun j => x (p j)) t = fun j => z (p j) := by
  induction t with
  | zero => exact ⟨x, hg, hfar, rfl⟩
  | succ t ih =>
    have ht' : 8*t ≤ (k-1)^2 := by omega
    obtain ⟨z, hz, hsep, eq⟩ := ih ht'
    obtain ⟨y, hy, hu, hysep, _⟩ :=
      lift_step hk p hf hp z (geom hk hz ht') hsep
    refine ⟨y, advance hk hz hu, hysep, ?_⟩
    rw [trajectory, eq]
    exact funext fun j => (hy j).symm

/-- An instance at every size large enough for the two blocks and the bridge.
The strict leftward-end movement is tested in the original labelled system. -/
theorem delay {k n : ℕ} (hk : 3 ≤ k) (hn : 3*k+1 ≤ n) :
    ∃ x₀ : Profile n, ∀ t : ℕ, 8*t ≤ (k-1)^2 → ¬ FrozenAt (4*(k:ℝ)^3) x₀ t := by
  obtain ⟨p, hf, hp⟩ := exists_fibers hk hn
  let R : ℝ := 4*(k:ℝ)^3
  let b : ℝ := (k:ℝ)*R+4*(k:ℝ)^2
  let x : ℕ → ℝ := fun i =>
    if i = 0 then -4*(k:ℝ)^2 else
    if i ≤ k+1 then ((i-1 : ℕ) : ℝ)*R else
    if i = k+2 then b else b + 2*R
  have hR : 0 < R := by
    have : 0 < k := by omega
    unfold R
    positivity
  have hr : x (k+2) = b := by simp [x]
  have hg : Good k 0 x := by
    apply initial hk _ _ hr
    · simp [x]
    · intro i hi
      simp [x, hi, R]
  have hfar : ∀ i : ℕ, k+2 < i → R < x i - x (k+2) := by
    intro i hi
    have hx : x i = b + 2*R := by
      simp [x, show i ≠ 0 by omega, show ¬ i ≤ k+1 by omega, hi.ne']
    rw [hx, hr]
    linarith only [hR]
  have hc : 0 < (Finset.univ.filter fun j => p j = 0).card := by
    rw [hf 0 (by omega), if_pos (Or.inl rfl)]
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hc
  have ha0 := (Finset.mem_filter.mp ha).2
  refine ⟨fun j => x (p j), ?_⟩
  intro t ht hfix
  obtain ⟨z, hz, hsep, eq⟩ := realize hk p hf hp x hg hfar t ht
  obtain ⟨y, hy, _, _, hmove⟩ := lift_step hk p hf hp z (geom hk hz ht) hsep
  unfold FrozenAt at hfix
  rw [trajectory, eq] at hfix
  have hstay : y (p a) = z (p a) := (hy a).trans (congrFun hfix a)
  rw [ha0] at hstay
  exact hmove.ne hstay.symm

#print axioms delay

end HK.Barrier
