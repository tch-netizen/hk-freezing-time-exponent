import Challenge
import HDBase

/-! The number of occupied positions pays once for each merger round. -/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


def sites (x : VectorProfile n d) : ℕ := by
  classical
  exact (Finset.univ.image x).card

theorem sites_le (x : VectorProfile n d) : sites x ≤ n := by
  classical
  unfold sites
  exact Finset.card_image_le.trans (by simp)

theorem count_step (x : VectorProfile n d) :
    sites (update 1 x) ≤ sites x ∧
    (sites (update 1 x) = sites x → noMerge x) := by
  classical
  let f := fun z : EuclideanSpace ℝ (Fin d) =>
    if h : ∃ i, x i = z then update 1 x h.choose else 0
  have hf (i : Fin n) : f (x i) = update 1 x i := by
    have h : ∃ j, x j = x i := ⟨i,rfl⟩
    dsimp [f]
    rw [dif_pos h]
    exact same_update (same_row h.choose_spec)
  have him : sites (update 1 x) = ((Finset.univ.image x).image f).card := by
    rw [Finset.image_image, show f ∘ x = update 1 x from funext hf]
    rfl
  rw [him]
  refine ⟨Finset.card_image_le, ?_⟩
  intro he i j hij
  have hinj := Finset.card_image_iff.mp he
  apply hinj (Finset.mem_image_of_mem x (Finset.mem_univ i))
    (Finset.mem_image_of_mem x (Finset.mem_univ j))
  rw [hf, hf, hij]

#print axioms count_step

end HK.Euclidean.HD
end
