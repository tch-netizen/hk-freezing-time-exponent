import Challenge
import PlanStart

noncomputable section
namespace HK.Wire.Plan

def state (k t : ℕ) := evolve (weights k) 1 (initial k) t

/-- A contact across the j-th designated mass on the left half.
The predicate asks about the actual closed-radius update graph. -/
def contact (k j t : ℕ) : Prop :=
  ∃ a b : Fin (size k), a.val = 7 + 2*pads k + 4*j ∧ b.val = a.val+2 ∧
    b ∈ heard 1 (state k t) a

def firstContact (k j t : ℕ) : Prop :=
  contact k j t ∧ ∀ s, s < t → ¬ contact k j s

theorem no_initial_contact {k : ℕ} (hk : 0 < k) (j : ℕ) : ¬ contact k j 0 := by
  rintro ⟨a,b,_,hb,he⟩
  have := ((heard_initial hk a b).mp he).1
  omega

theorem first_contact_before {k j t : ℕ} (h : contact k j t) :
    ∃ s, s ≤ t ∧ firstContact k j s := by
  classical
  have he : ∃ s, contact k j s := ⟨t, h⟩
  exact ⟨Nat.find he, Nat.find_min' he h, Nat.find_spec he,
    fun _ hlt => Nat.find_min he hlt⟩

/-- It is enough to force a wait after each first contact up through the
deadline of interest. No graph information after the last contact is needed. -/
def Waits (k : ℕ) : Prop :=
  ∀ j t : ℕ, j+1 < k → 2*t ≤ k^3 → firstContact k (j+1) t →
    ∃ s, firstContact k j s ∧ s+k^2 ≤ t

def EdgeSurvives (k : ℕ) : Prop :=
  ∀ t : ℕ, 2*t ≤ k^3 → (∀ s, s ≤ t → ¬ contact k (k-1) s) →
    0 < pressure (weights k) 1 (state k t) 1

theorem contact_time {k : ℕ} (hk : 0 < k) (hw : Waits k) (j t : ℕ)
    (hj : j < k) (ht : 2*t ≤ k^3) (hc : firstContact k j t) :
    j*k^2 < t := by
  induction j generalizing t with
  | zero =>
    rw [zero_mul]
    exact Nat.pos_of_ne_zero (fun he => no_initial_contact hk 0 (he ▸ hc.1))
  | succ j ih =>
    obtain ⟨s,hs,hle⟩ := hw j t hj ht hc
    have hprev := ih s (by omega) (by omega) hs
    rw [Nat.succ_mul]
    omega

theorem before_last {k : ℕ} (hk : 2 ≤ k) (hw : Waits k) {t : ℕ}
    (ht : 2*t ≤ k^3) : ∀ s, s ≤ t → ¬ contact k (k-1) s := by
  intro s hs hc
  obtain ⟨u,hu,hfirst⟩ := first_contact_before hc
  have hlt := contact_time (by omega : 0 < k) hw (k-1) u (by omega) (by omega) hfirst
  have hmul := Nat.mul_le_mul_right (k^2) (show k ≤ 2*(k-1) by omega)
  rw [Nat.mul_assoc, show k*k^2 = k^3 by ring] at hmul
  omega

theorem move_from_pressure {k t : ℕ} (hk : 0 < k)
    (hp : 0 < pressure (weights k) 1 (state k t) 1) :
    state k (t+1) ≠ state k t := by
  let a : Fin (size k) := ⟨0, by unfold size; omega⟩
  have he := pressure_velocity (weights_pos hk) (show (0:ℝ) < 1 by norm_num) (state k t) a
  intro h
  change siteMean (weights k) 1 (state k t) = state k t at h
  rw [h, sub_self, mul_zero] at he
  have hz : pressure (weights k) 1 (state k t) 0 = 0 := by simp [pressure]
  change 0 = pressure (weights k) 1 (state k t) 1 - pressure (weights k) 1 (state k t) 0 at he
  linarith

theorem delay_of_waits (h : ∃ K, ∀ k : ℕ, K ≤ k → Waits k ∧ EdgeSurvives k) :
    Delay := by
  obtain ⟨K, hs⟩ := h
  refine ⟨max 2 K, ?_⟩
  intro k hk hpos t ht
  obtain ⟨hw,he⟩ := hs k (by omega)
  exact move_from_pressure hpos (he t ht (before_last (by omega) hw ht))

#print axioms no_initial_contact
#print axioms first_contact_before
#print axioms contact_time
#print axioms before_last
#print axioms move_from_pressure
#print axioms delay_of_waits

end HK.Wire.Plan
end
