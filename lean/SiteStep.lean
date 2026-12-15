import Challenge
import Update
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace HK.Barrier

/-- The geometric hypotheses force exactly the three consecutive site indices,
with the range cut off at the ends. External labels may be arbitrarily ordered. -/
private theorem site_proximity {k : ℕ} {x : ℕ → ℝ} {R : ℝ}
    (hgeo : (∀ i : ℕ, i ≤ k+1 → x i < x (i+1) ∧ x (i+1)-x i ≤ R) ∧
      (∀ i : ℕ, i ≤ k → R < x (i+2) - x i))
    (hfar : ∀ i : ℕ, k+2 < i → R < x i - x (k+2))
    (i : ℕ) (hi : i ≤ k+2) (a : ℕ) :
    |x a - x i| ≤ R ↔ a ≤ k+2 ∧ a ≤ i+1 ∧ i ≤ a+1 := by
  have hm : ∀ u v : ℕ, u ≤ v → v ≤ k+2 → x u ≤ x v := by
    intro u v huv
    induction v, huv using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ v _ ih =>
      intro hv
      exact (ih (by omega)).trans (hgeo.1 v (by omega)).1.le
  have hpos : 0 ≤ R := (sub_nonneg.mpr (hgeo.1 0 (by omega)).1.le).trans
    (hgeo.1 0 (by omega)).2
  rw [abs_sub_le_iff]
  constructor
  · rintro ⟨ha, hb⟩
    have hak : a ≤ k+2 := by
      by_contra! h
      linarith only [hfar a h, hm i (k+2) hi le_rfl, ha]
    refine ⟨hak, ?_, ?_⟩
    · by_contra! h
      linarith only [hgeo.2 i (by omega), hm (i+2) a (by omega) hak, ha]
    · by_contra! h
      linarith only [hgeo.2 a (by omega), hm (a+2) i (by omega) hi, hb]
  · rintro ⟨hak, hai, hia⟩
    rcases (show a = i ∨ a = i+1 ∨ i = a+1 by omega) with h | h | h
    · subst a
      simp [hpos]
    · subst a
      exact ⟨(hgeo.1 i (by omega)).2,
        (sub_nonpos.mpr (hgeo.1 i (by omega)).1.le).trans hpos⟩
    · subst i
      exact ⟨(sub_nonpos.mpr (hgeo.1 a (by omega)).1.le).trans hpos,
        (hgeo.1 a (by omega)).2⟩

/-- Sum on the original labels by grouping them according to their sites. -/
private theorem sum_by_site {n : ℕ} (p : Fin n → ℕ) (s : Finset (Fin n))
    (t : Finset ℕ) (hs : ∀ j, j ∈ s ↔ p j ∈ t) (f : ℕ → ℝ) :
    (∑ j ∈ s, f (p j)) =
      ∑ i ∈ t, ((Finset.univ.filter fun j => p j = i).card : ℝ) * f i := by
  have hm : ∀ j ∈ s, p j ∈ t := fun j h => (hs j).mp h
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro i hi
  have hset : (s.filter fun j => p j = i) =
      (Finset.univ.filter fun j => p j = i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨(hs j).mpr (h.symm ▸ hi), h⟩⟩
  rw [hset, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg f (Finset.mem_filter.mp hj).2

private theorem average_sites {k n : ℕ} (hk : 3 ≤ k) (p : Fin n → ℕ)
    (hf : ∀ i : ℕ, i ≤ k+2 → (Finset.univ.filter fun j => p j = i).card =
      (if i = 0 ∨ i = k+2 then k else 1))
    (x y : ℕ → ℝ) {R : ℝ}
    (hgeo : (∀ i : ℕ, i ≤ k+1 → x i < x (i+1) ∧ x (i+1)-x i ≤ R) ∧
      (∀ i : ℕ, i ≤ k → R < x (i+2) - x i))
    (hfar : ∀ i : ℕ, k+2 < i → R < x i - x (k+2))
    (hy : ∀ j : Fin n, y (p j) = HK.step R (fun a => x (p a)) j)
    (i : ℕ) (hi : i ≤ k+2) (t : Finset ℕ)
    (ht : ∀ a : ℕ, a ∈ t ↔ a ≤ k+2 ∧ a ≤ i+1 ∧ i ≤ a+1) :
    y i = (∑ a ∈ t, ((Finset.univ.filter fun j => p j = a).card : ℝ) * x a) /
      (∑ a ∈ t, ((Finset.univ.filter fun j => p j = a).card : ℝ)) := by
  have hcard : 0 < (Finset.univ.filter fun j => p j = i).card := by
    rw [hf i hi]
    split <;> omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
  have hp : p j = i := (Finset.mem_filter.mp hj).2
  have hyj := hy j
  rw [hp, HK.step] at hyj
  let s := HK.neighbors R (fun a => x (p a)) j
  have hs : ∀ a, a ∈ s ↔ p a ∈ t := by
    intro a
    simp only [s, HK.neighbors, Finset.mem_filter, Finset.mem_univ, true_and, hp,
      site_proximity hgeo hfar i hi (p a), ht]
  have hd := sum_by_site p s t hs (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hd
  exact hyj.trans (congrArg₂ (fun a b : ℝ => a / b) (sum_by_site p s t hs x) hd)

/-- A label-preserving HK step under the displayed separation hypotheses is
exactly the weighted simultaneous site update. Each endpoint has k labels. -/
theorem site_step {k n : ℕ} (hk : 3 ≤ k) (p : Fin n → ℕ)
    (hf : ∀ i : ℕ, i ≤ k+2 → (Finset.univ.filter fun j => p j = i).card =
      (if i = 0 ∨ i = k+2 then k else 1))
    (x y : ℕ → ℝ)
    (hgeo : (∀ i : ℕ, i ≤ k+1 →
      x i < x (i+1) ∧ x (i+1)-x i ≤ 4*(k:ℝ)^3) ∧
      (∀ i : ℕ, i ≤ k → 4*(k:ℝ)^3 < x (i+2) - x i))
    (hfar : ∀ i : ℕ, k+2 < i → 4*(k:ℝ)^3 < x i - x (k+2))
    (hy : ∀ j : Fin n, y (p j) = HK.step (4*(k:ℝ)^3) (fun a => x (p a)) j) :
    Update k x y := by
  have hav := average_sites hk p hf x y hgeo hfar hy
  have hzero : (Finset.univ.filter fun j => p j = 0).card = k := by
    simp [hf 0 (by omega)]
  have hend : (Finset.univ.filter fun j => p j = k+2).card = k := by
    simp [hf (k+2) le_rfl]
  have hint : ∀ i : ℕ, 1 ≤ i → i ≤ k+1 →
      (Finset.univ.filter fun j => p j = i).card = 1 := by
    intro i hi hi'
    rw [hf i (by omega), if_neg (by omega)]
  constructor
  · rw [hav 0 (by omega) {0,1} (by intro a; simp; omega)]
    simp [Finset.sum_insert, hzero, hint 1 (by omega) (by omega)]
  · rw [hav 1 (by omega) {0,1,2} (by intro a; simp; omega)]
    simp [Finset.sum_insert, hzero, hint 1 (by omega) (by omega),
      hint 2 (by omega) (by omega)]
    ring
  · intro i hi hi'
    rw [hav (i+1) (by omega) {i,i+1,i+2} (by intro a; simp; omega)]
    have h1 : i ∉ ({i+1,i+2} : Finset ℕ) := by simp
    have h2 : i+1 ∉ ({i+2} : Finset ℕ) := by simp
    rw [Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_insert h1, Finset.sum_insert h2]
    simp [hint i hi (by omega), hint (i+1) (by omega) (by omega),
      hint (i+2) (by omega) (by omega)]
    ring
  · rw [hav (k+1) (by omega) {k,k+1,k+2} (by intro a; simp; omega)]
    have h1 : k ∉ ({k+1,k+2} : Finset ℕ) := by simp
    have h2 : k+1 ∉ ({k+2} : Finset ℕ) := by simp
    rw [Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_insert h1, Finset.sum_insert h2]
    simp [hint k (by omega) (by omega), hint (k+1) (by omega) (by omega), hend]
    ring
  · rw [hav (k+2) le_rfl {k+1,k+2} (by intro a; simp; omega)]
    have h2 : k+1 ∉ ({k+2} : Finset ℕ) := by simp
    rw [Finset.sum_insert h2, Finset.sum_insert h2]
    simp [hint (k+1) (by omega) (by omega), hend]
    ring

#print axioms site_step

end HK.Barrier
