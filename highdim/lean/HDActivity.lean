import Challenge
import HDTilt

/-! A label is active if it hears any position other than its own.
The label may still be balanced by opposite forces. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


def awake (x : VectorProfile n d) (i : Fin n) : Prop :=
  ∃ j ∈ listeners 1 x i, x j ≠ x i

def wakes (x : VectorProfile n d) : Prop :=
  ∃ i, awake (update 1 x) i ∧ ¬ awake x i

def wakeCost (x : VectorProfile n d) : ℕ := by
  classical
  exact if wakes x then 1 else 0

def wakeRounds (x : VectorProfile n d) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, wakeCost (orbit 1 x t)

variable {x b : VectorProfile n d} {i j : Fin n}

theorem awake_neighbor (hi : awake x i) (h : j ∈ listeners 1 x i) : awake x j := by
  by_cases he : x i = x j
  · obtain ⟨k,hk,hne⟩ := hi
    rw [same_row he] at hk
    exact ⟨k,hk,he ▸ hne⟩
  exact ⟨i,mem_symm.mp h,he⟩

theorem sleeping (h : ¬ awake x i) : update 1 x i = x i := by
  have hs := force_length x i
  rw [Finset.sum_eq_zero (fun j hj => by
    have he : x j = x i := by by_contra hne; exact h ⟨j,hj,hne⟩
    rw [he,sub_self,norm_zero])] at hs
  have hz : speed x i = 0 := le_antisymm
    (le_of_mul_le_mul_left (by simpa using hs) (deg_pos x i)) (speed_nn x i)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

theorem some_awake (hx : update 1 x ≠ x) : ∃ i, awake x i := by
  by_contra h
  exact hx (funext fun i => sleeping fun hi => h ⟨i,hi⟩)

theorem awakening_neighbor (h : awake (update 1 x) i) (hi : ¬ awake x i) :
    ∃ j ∈ listeners 1 (update 1 x) i, awake x j := by
  obtain ⟨j,hj,hne⟩ := h
  refine ⟨j,hj,?_⟩
  by_contra hsleep
  rw [sleeping hsleep,sleeping hi] at hne
  rw [mem_row,sleeping hsleep,sleeping hi] at hj
  exact hi ⟨j,mem_row.mpr hj,hne⟩

theorem wakeCost_one (h : awake (update 1 x) i) (hi : ¬ awake x i) :
    wakeCost x = 1 := by
  classical
  rw [wakeCost,if_pos (show wakes x from ⟨i,h,hi⟩)]

theorem awake_action (hn : 1 ≤ (n:ℝ)) (hf : frame x b) (hm : noMerge x) (hi : awake x i) :
    (n:ℝ) ≤ 16 * action x (slopes x b (point x b i)) := by
  obtain ⟨j,hj,hne⟩ := hi
  have hex : (outer x i).Nonempty := by
    by_cases he : exposed x i
    · exact ⟨i,mem_outer.mpr ⟨self_in x i,he⟩⟩
    refine ⟨j,mem_outer.mpr ⟨hj,?_⟩⟩
    by_contra h
    exact hne (equal_of_short hm hj he h).symm
  apply le_trans _ (center_action hn hf i)
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast Finset.card_pos.mpr hex)

#print axioms sleeping
#print axioms awakening_neighbor
#print axioms awake_action

end HK.Euclidean.HD
end
