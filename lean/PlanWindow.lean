import Challenge
import WindowWait
import Layout
import Ordinary
import PlanStart

/-! Construct the central comparison interval for the explicit symmetric
plan. Its ends lie in the two pads, beyond the optional two-step links. -/

namespace HK.Wire.Plan

variable {k r : ℕ} {x : Fin (size k) → ℝ}

private theorem odd_mass (a : Fin (size k)) (ha : 7 ≤ a.val)
    (ha' : a.val+7 ≤ 2*middle k) (ho : a.val % 2 = 1) : weights k a = 1 := by
  have h : 7 ≤ min a.val (2*middle k-a.val) := by omega
  have h' : min a.val (2*middle k-a.val) % 2 = 1 := by omega
  unfold weights leftMass
  split_ifs <;> omega

private theorem odd_small (a : Fin (size k)) (ho : a.val % 2 = 1) :
    (weights k a:ℝ) ≤ 2 := by
  have ha := a.isLt
  unfold size at ha
  have h' : min a.val (2*middle k-a.val) % 2 = 1 := by omega
  suffices weights k a ≤ 2 by exact_mod_cast this
  unfold weights leftMass
  split_ifs <;> omega

private theorem bounded_mass (a : Fin (size k)) (ha : 1 ≤ a.val)
    (ha' : a.val+1 ≤ 2*middle k) : (weights k a:ℝ) ≤ 2*(q:ℝ) := by
  have h : min a.val (2*middle k-a.val) ≠ 0 := by omega
  unfold weights leftMass
  rw [if_neg h]
  split_ifs <;> norm_num [q, c, d]

private theorem product_left (k j : ℕ) (hj : 1 ≤ j) :
    q ≤ leftMass k j * leftMass k (j+1) ∧ leftMass k j * leftMass k (j+1) ≤ 2500000000000 := by
  by_cases h : 7 ≤ j
  · rcases tail_product k j h with e | e <;> rw [e] <;> decide
  obtain ⟨_, h₁, h₂, h₃, h₄, h₅, h₆⟩ := prefix_products k
  have he : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [h₁, h₂, h₃, h₄, h₅, h₆, c, d, q]

/-- Every adjacent mass product except at the endpoint crowds. -/
theorem interior_products (a : Fin (2*middle k)) (ha : 1 ≤ a.val)
    (ha' : a.val+1 < 2*middle k) :
    (q:ℝ) ≤ (weights k a.castSucc:ℝ) * weights k a.succ ∧
    (weights k a.castSucc:ℝ) * weights k a.succ ≤ (5/2)*(q:ℝ) := by
  let j := min a.val (2*middle k-1-a.val)
  have he : weights k a.castSucc * weights k a.succ = leftMass k j * leftMass k (j+1) := by
    unfold weights j
    change leftMass k (min a.val (2*middle k-a.val)) *
      leftMass k (min (a.val+1) (2*middle k-(a.val+1))) = _
    by_cases h : a.val < middle k
    · rw [min_eq_left (by omega : a.val ≤ 2*middle k-a.val),
        min_eq_left (by omega : a.val+1 ≤ 2*middle k-(a.val+1)),
        min_eq_left (by omega : a.val ≤ 2*middle k-1-a.val)]
    · rw [min_eq_right (by omega : 2*middle k-a.val ≤ a.val),
        min_eq_right (by omega : 2*middle k-(a.val+1) ≤ a.val+1),
        min_eq_right (by omega : 2*middle k-1-a.val ≤ a.val),
        show 2*middle k-(a.val+1) = 2*middle k-1-a.val by omega,
        show 2*middle k-a.val = 2*middle k-1-a.val+1 by omega, Nat.mul_comm]
  obtain ⟨hl,hu⟩ := product_left k j (by unfold j; omega)
  rw [← Nat.cast_mul, he, show (5/2)*(q:ℝ) = (↑(2500000000000:ℕ):ℝ) by norm_num [q]]
  exact ⟨Nat.cast_le.mpr hl, Nat.cast_le.mpr hu⟩

theorem window_products (a : Fin (2*middle k)) (ha : 2 ≤ a.val)
    (ha' : a.val+3 ≤ 2*middle k) :
    (q:ℝ) ≤ (weights k a.castSucc:ℝ) * weights k a.succ ∧
    (weights k a.castSucc:ℝ) * weights k a.succ ≤ (5/2)*(q:ℝ) :=
  interior_products a (by omega) (by omega)

private theorem heard_small (hx : UnitGeometry x) (a : Fin (size k)) :
    (heard 1 x a).card ≤ 5 := by
  let f (b : Fin (size k)) := b.val+2-a.val
  refine (Finset.card_le_card_of_injOn f (t := Finset.range 5) ?_ ?_).trans_eq
    (Finset.card_range _)
  · intro b hb
    have hl := hx.far a b hb
    rw [Finset.mem_range]
    unfold f
    omega
  · intro b hb c hc he
    have hb' := (hx.heard_iff a b).mp hb
    have hc' := (hx.heard_iff a c).mp hc
    unfold f at he
    exact Fin.ext (by omega)

private theorem odd_contact (hskip : OnlySkips k r x) (a b : Fin (size k))
    (hb : b.val = a.val+2) (hh : b ∈ heard 1 x a) :
    a.val % 2 = 1 ∧ b.val % 2 = 1 := by
  have h := b.isLt
  unfold size at h
  obtain ⟨u, _, hu⟩ := hskip a b hb hh
  omega

/-- Every non-self contact here has an endpoint of mass at most two.
There are at most five sites in the listening set, including the site itself. -/
theorem window_inertia (hx : UnitGeometry x) (hskip : OnlySkips k r x)
    (a : Fin (size k)) (ha : 2 ≤ a.val) (ha' : a.val+2 ≤ 2*middle k) :
    unitInertia (weights k) x a ≤ 8*(q:ℝ)^2 := by
  let S := heard 1 x a
  have hself : a ∈ S := by simp [S, heard]
  have bound (b : Fin (size k)) (hb : b ∈ S.erase a) :
      (weights k a:ℝ) * weights k b ≤ 4*(q:ℝ) := by
    obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hb
    have h := (hx.heard_iff a b).mp hb
    have ho : a.val % 2 = 1 ∨ b.val % 2 = 1 := by
      rcases h with h | ⟨h | h, _⟩
      · omega
      · exact Or.inl (odd_contact hskip a b h hb).1
      · have ha₀ : a ∈ heard 1 x b := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (abs_sub_comm _ _).le.trans (Finset.mem_filter.mp hb).2⟩
        exact Or.inr (odd_contact hskip b a h ha₀).1
    have hb' : 1 ≤ b.val ∧ b.val+1 ≤ 2*middle k := by omega
    rcases ho with ho | ho
    · have h₀ := mul_le_mul (odd_small a ho) (bounded_mass b hb'.1 hb'.2)
        (Nat.cast_nonneg _) (by norm_num)
      linarith only [h₀]
    · have h₀ := mul_le_mul (bounded_mass a (by omega) (by omega)) (odd_small b ho)
        (Nat.cast_nonneg _) (by positivity)
      linarith only [h₀]
  have hc : ((S.erase a).card:ℝ) ≤ 5 := by
    exact_mod_cast ((Finset.card_le_card (Finset.erase_subset a S)).trans (heard_small hx a))
  have hw := bounded_mass a (by omega) (by omega)
  unfold unitInertia
  rw [Finset.mul_sum]
  change (∑ b ∈ S, (weights k a:ℝ) * weights k b) ≤ _
  rw [← Finset.add_sum_erase S (fun b => (weights k a:ℝ) * weights k b) hself]
  calc
    _ ≤ (2*(q:ℝ))*(2*(q:ℝ)) + ∑ _j ∈ S.erase a, 4*(q:ℝ) :=
      add_le_add (mul_self_le_mul_self (Nat.cast_nonneg _) hw) (Finset.sum_le_sum bound)
    _ ≤ (2*(q:ℝ))*(2*(q:ℝ)) + 5*(4*(q:ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity))
    _ ≤ 8*(q:ℝ)^2 := by norm_num [q]

#print axioms window_products
#print axioms window_inertia


/-- An unpaired gap has just the ordinary diagonal stiffness. -/
theorem unpaired_stiffness (hx : UnitGeometry x) (hskip : OnlySkips k r x)
    (a : Fin (2*middle k))
    (hfree : ∀ u, u < r → ∀ t : ℕ,
      t = 7+2*pads k+4*u ∨ t+2+(7+2*pads k+4*u) = 2*middle k →
      t ≤ a.val → a.val ≤ t+1 → False)
    (b : Fin (2*middle k)) : stiffness (weights k) 1 x a b =
      if b = a then (weights k a.castSucc:ℝ) * weights k a.succ else 0 := by
  rw [stiffness_contacts (weights k) hx.near hx.far]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun t _ => ?_)
  by_cases ht : t.val ≤ a.val ∧ a.val ≤ t.val+1
  · suffices hz : skipWeight (weights k) 1 x t = 0 by rw [hz, zero_mul, zero_mul]
    by_cases ht' : t.val+1 < 2*middle k
    · let j : Fin (size k) := ⟨t.val+2, Nat.succ_lt_succ ht'⟩
      have hj : j.val = t.val+2 := rfl
      have hcast : t.castSucc.val = t.val := rfl
      rw [skipWeight_eq (weights k) 1 x t j hj]
      refine if_neg fun hh => ?_
      obtain ⟨u,hu,h⟩ := hskip t.castSucc j hj hh
      exact hfree u hu t.val (by omega) ht.1 ht.2
    · exact dif_neg ht'
  · rw [pairMask, if_neg ht, mul_zero, zero_mul]

private theorem target_masses (hr : r < k) (i : Fin (2*middle k))
    (hi : i.val = 7+2*pads k+4*r) :
    weights k i.castSucc = 1 ∧ weights k i.succ = c := by
  have hm : middle k = 8+2*pads k+4*k := rfl
  have hl : i.castSucc.val = i.val := rfl
  have hr' : i.succ.val = i.val+1 := rfl
  refine ⟨odd_mass i.castSucc (by omega) (by omega) (by omega), ?_⟩
  unfold weights
  rw [min_eq_left (by omega : i.succ.val ≤ 2*middle k-i.succ.val)]
  unfold leftMass
  split_ifs <;> first | rfl | omega

/-- A symmetric interval of gaps of length at most three times the
diffusion scale, with all omitted gaps far from the left target. -/
theorem window_embedding (hk : 2 ≤ k) (hr : r < k) (i : Fin (2*middle k))
    (hi : i.val = 7+2*pads k+4*r) :
    ∃ (l : ℕ) (e : Fin l → Fin (2*middle k)), l ≤ 3*(q^100*k) ∧
      Function.Injective e ∧ (∀ a, 4 ≤ (e a).val ∧ (e a).val+4 ≤ 2*middle k) ∧
      (∀ j, j ∉ Set.range e →
        (j.val+q^100*k ≤ i.val ∨ i.val+q^100*k ≤ j.val) ∧
        (j.val < 7+2*pads k ∨ 2*middle k ≤ j.val+7+2*pads k)) := by
  have hm : middle k = 8+2*pads k+4*k := rfl
  have hsmall : 16*k ≤ q^100*k := Nat.mul_le_mul_right k (by decide : 16 ≤ q^100)
  have hlarge : q^100*k ≤ pads k := Nat.mul_le_mul_right k (by decide : q^100 ≤ padScale)
  let R := q^100*k+4*k+4
  let L := middle k-R
  have hradius : R = q^100*k+4*k+4 := rfl
  have hleft : L+R = middle k := by unfold L; omega
  let e : Fin (2*R) → Fin (2*middle k) := fun a => ⟨L+a.val, by omega⟩
  have he (a) : (e a).val = L+a.val := rfl
  refine ⟨2*R, e, by omega, ?_, ?_, ?_⟩
  · intro a b h
    have heq := congrArg Fin.val h
    rw [he, he] at heq
    exact Fin.ext (by omega)
  · intro a
    rw [he]
    omega
  · intro j hj
    have hedges : j.val < L ∨ L+2*R ≤ j.val := by
      by_contra h
      exact hj ⟨⟨j.val-L, by omega⟩, Fin.ext (show L+(j.val-L) = j.val by omega)⟩
    omega

#print axioms unpaired_stiffness
#print axioms window_embedding

/-- Ordinary rates are valid up to the gap next to the exceptional
endpoint on each side. At index one the left-move estimate is vacuous. -/
theorem window_ordinary_rates (hk : 0 < k) (hx : UnitGeometry x)
    (hskip : OnlySkips k r x) (i : Fin (2*middle k)) (hi : 1 ≤ i.val)
    (hi' : i.val+1 < 2*middle k)
    (hrow : ∀ j, stiffness (weights k) 1 x i j =
      if j = i then (weights k i.castSucc:ℝ) * weights k i.succ else 0) :
    Rates (operator (stiffness (weights k) 1 x) (mobility (weights k) 1 x)) i := by
  have hw := weights_pos hk
  have hmass (a : Fin (size k)) : 1 ≤ (weights k a:ℝ) :=
    by exact_mod_cast (show 1 ≤ weights k a from hw a)
  obtain ⟨hl, hu⟩ := interior_products i hi hi'
  obtain ⟨hL, hR⟩ := ordinary_rates hw hx i hi hi'
  refine ordinary_row i hrow (hmass _) (hmass _) hu hL hR
    (mobility_nonneg _ _ _) (mobility_nonneg _ _ _) ?_
  intro hi₂
  exact ordinary_left hl (one_le_unitInertia hw x i.castSucc)
    (window_inertia hx hskip i.castSucc hi₂ (show i.val+2 ≤ 2*middle k by omega))

/-- The central interval supplies every static hypothesis of the
waiting-time argument. Its target is the first gap of the next left
triple. The only operator hypothesis is positivity on interior rows. -/
theorem plan_window {i g : Fin (2*middle k)} (hk : 2 ≤ k) (hr : r < k)
    (hi : i.val = 7+2*pads k+4*r) (hg : i.val = g.val+3)
    (hx : UnitGeometry x) (hskip : OnlySkips k r x)
    (hp : ∀ a : Fin (2*middle k), 2 ≤ a.val → a.val+2 < 2*middle k →
      ∀ b, 0 ≤ operator (stiffness (weights k) 1 x) (mobility (weights k) 1 x) a b) :
    WindowData k (weights k) x i g := by
  have hm : middle k = 8+2*pads k+4*k := rfl
  have plain (a : Fin (2*middle k)) (hlo : g.val < a.val) (hhi : a.val ≤ i.val+1) :
      ∀ j, stiffness (weights k) 1 x a j =
        if j = a then (weights k a.castSucc:ℝ) * weights k a.succ else 0 :=
    unpaired_stiffness hx hskip a (by intro u hu t ht h₁ h₂; omega)
  have rates (a : Fin (2*middle k)) (hlo : g.val < a.val) (hhi : a.val ≤ i.val+1) :=
    window_ordinary_rates (by omega : 0 < k) hx hskip a (by omega) (by omega) (plain a hlo hhi)
  refine ⟨hg, ?_, ?_, ?_, ?_, ?_⟩
  · intro a hu hl j hj
    rw [plain a (by omega) hu, if_neg hj]
  · obtain ⟨h₁,h₂⟩ := target_masses hr i hi
    rw [plain i (by omega) (by omega), if_pos rfl, h₁, h₂]
    norm_num [c, q]
  · exact (show 1/(8*(q:ℝ)) ≤ 1/(3*(q:ℝ)) by norm_num [q]).trans
      (rates i (by omega) (by omega)).2.1
  · intro a b ha hb he
    exact (rates a ha (by omega)).2.2 b he (by omega)
  · obtain ⟨l,e,hl,he,hint,hout⟩ := window_embedding hk hr i hi
    refine ⟨l,e,hl,he,?_,?_,?_,?_,?_,fun j hj => (hout j hj).1⟩
    · intro a
      have := hint a
      omega
    · intro a j hl hu
      have := hint a
      exact window_inertia hx hskip j (by omega) (by omega)
    · intro a j hj
      have hpad := (hout j hj).2
      have hneq : e a ≠ j := fun h => hj ⟨a,h⟩
      rw [stiffness_symm (weights k) 1 x (e a) j,
        unpaired_stiffness hx hskip j (by intro u hu t ht h₁ h₂; omega), if_neg hneq]
    · intro a
      have := hint a
      exact (window_products (e a) (by omega) (by omega)).1
    · intro a
      have := hint a
      exact hp (e a) (by omega) (by omega)

#print axioms interior_products
#print axioms window_ordinary_rates
#print axioms plan_window

end HK.Wire.Plan
