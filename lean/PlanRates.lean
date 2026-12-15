import Challenge
import Ordinary
import PlanWindow

namespace HK.Wire.Plan

variable {n k r : ℕ} {x : Fin (size k) → ℝ}
  {K : Matrix (Fin n) (Fin n) ℝ} {v : Fin (n+1) → ℝ} {f g : Fin n}

theorem PairRows.rates (h : PairRows K v f g) :
    Rates (operator K v) f ∧ Rates (operator K v) g := by
  have hc : 0 < (c:ℝ) := by norm_num [c]
  have hd : 0 < (d:ℝ) := by norm_num [d]
  have hf := operator_pair_left f g h.next hc hd h.left h.vL h.vM h.vR
  have hg := operator_pair_right f g h.next hc hd h.right h.vL h.vM h.vR
  have hfg := h.next
  constructor
  · refine ⟨fun j => ?_, ?_, fun j hj _ => ?_⟩
    · rw [hf]
      split_ifs <;> norm_num [c,d]
    · rw [hf, if_neg (by omega : f.val+1 ≠ f.val), if_pos rfl]
      norm_num [c,d,q]
    · rw [hf, if_pos hj]
      norm_num [c,d,q]
  · refine ⟨fun j => ?_, ?_, fun j hj _ => ?_⟩
    · rw [hg]
      split_ifs <;> norm_num [c,d]
    · rw [hg, if_neg (by omega : g.val+1 ≠ f.val), if_neg (by omega : g ≠ f), if_pos rfl]
      norm_num [c,d,q]
    · rw [hg, if_neg (by omega : j.val+1 ≠ f.val), if_pos (by omega : j = f)]
      norm_num [c,d,q]

theorem PairRows.sums (h : PairRows K v f g) :
    (∑ j, K f j) = (c:ℝ)+2 ∧ (∑ j, K g j) = (c:ℝ)+2 := by
  have hne : f ≠ g := by have := h.next; omega
  have hf (j : Fin n) :
      K f j = (if j = f then (c:ℝ)+1 else 0) + (if j = g then 1 else 0) := by
    rw [h.left]
    split_ifs <;> first | omega | ring
  have hg (j : Fin n) :
      K g j = (if j = f then 1 else 0) + (if j = g then (c:ℝ)+1 else 0) := by
    rw [h.right]
    split_ifs <;> first | omega | ring
  simp only [hf, hg, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  constructor <;> ring

theorem large_crowd (hk : 0 < k) : 1000*(q:ℝ) ≤ crowd k := by
  have h : 1000*q ≤ crowd k := (Nat.le_mul_of_pos_right _
    (show 0 < padScale from Nat.pow_pos (by decide : 0 < q))).trans
      (Nat.le_mul_of_pos_right _ hk)
  exact_mod_cast h

theorem at_front (i : Fin (2*middle k)) (hi : i.val ≤ 1) :
    (weights k i.castSucc:ℝ) * weights k i.succ =
      if i.val = 0 then (crowd k:ℝ) else (q:ℝ) := by
  have h : 8 ≤ middle k := by unfold middle; omega
  simp only [weights, show i.castSucc.val = i.val from rfl, Fin.val_succ, min_eq_left
    (show i.val ≤ 2*middle k-i.val by omega), min_eq_left
    (show i.val+1 ≤ 2*middle k-(i.val+1) by omega)]
  rcases show i.val = 0 ∨ i.val = 1 by omega with h|h <;> simp [h, leftMass]

theorem product_band (i : Fin (2*middle k)) (hl : 1 ≤ i.val)
    (hr : i.val+3 ≤ 2*middle k) :
    (q:ℝ) ≤ (weights k i.castSucc:ℝ) * weights k i.succ ∧
    (weights k i.castSucc:ℝ) * weights k i.succ ≤ 5/2*(q:ℝ) := by
  by_cases hi : i.val ≤ 1
  · rw [at_front i hi, if_neg (by omega : i.val ≠ 0)]
    norm_num [q]
  exact window_products i (by omega) hr

theorem rates_of_class (hk : 0 < k) (hx : UnitGeometry x) (hs : OnlySkips k r x)
    (i : Fin n) (a : Fin (2*middle k)) (he : a.val = i.val)
    (hl : 1 ≤ a.val) (hr : a.val+3 ≤ 2*middle k)
    (hL : v i.castSucc = mobility (weights k) 1 x a.castSucc)
    (hR : v i.succ = mobility (weights k) 1 x a.succ ∨ v i.succ = 0)
    (ht : (∀ j, K i j = if j = i then (weights k a.castSucc:ℝ) * weights k a.succ else 0)
      ∨ (∃ g, PairRows K v i g) ∨ ∃ f, PairRows K v f i) :
    Rates (operator K v) i := by
  rcases ht with ht | ⟨g,hg⟩ | ⟨f,hf⟩
  · have hw := weights_pos hk
    have h1 (j : Fin (size k)) : 1 ≤ (weights k j:ℝ) := by exact_mod_cast (hw j : 1 ≤ _)
    have ho := ordinary_rates hw hx a hl (by omega)
    have hb := product_band a hl hr
    refine ordinary_row i ht (h1 _) (h1 _) hb.2 ?_ ?_ ?_ ?_ ?_
    · rw [hL]
      exact ho.1
    · rcases hR with H|H
      · rw [H]
        exact ho.2
      · rw [H, mul_zero]
        positivity
    · rw [hL]
      exact mobility_nonneg _ _ _
    · rcases hR with H|H
      · rw [H]
        exact mobility_nonneg _ _ _
      · exact H.ge
    · intro hi
      rw [hL]
      exact ordinary_left hb.1 (one_le_unitInertia hw x a.castSucc)
        (window_inertia hx hs _ (by simpa using (show 2 ≤ a.val by omega))
          (by simp; omega))
  · exact hg.rates.1
  · exact hf.rates.2

#print axioms PairRows.rates
#print axioms PairRows.sums
#print axioms large_crowd
#print axioms at_front
#print axioms product_band
#print axioms rates_of_class

end HK.Wire.Plan
