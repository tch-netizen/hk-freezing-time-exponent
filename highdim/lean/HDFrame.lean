import Challenge
import HDSpan

/-!
Keep the actual contact graph, but use translated positions as test
points. A single translation per initial strip class works for all time.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace HK.Euclidean.HD

variable {n d : ℕ}


def point (x b : VectorProfile n d) (i : Fin n) := x i - b i

def frame (x b : VectorProfile n d) : Prop :=
  (∀ i, ‖point x b i‖ ≤ 2 * (n:ℝ)) ∧
  ∀ i j, j ∈ listeners 1 x i → b i = b j

def cell (x : VectorProfile n d) (i : Fin n) : Set (Fin n) :=
  {j | ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 → ∀ a : ℝ,
    (∀ k, ⟪u,x k⟫ ≤ a ∨ a+1 < ⟪u,x k⟫) → (⟪u,x i⟫ ≤ a ↔ ⟪u,x j⟫ ≤ a)}

theorem cell_nonempty (x : VectorProfile n d) (i : Fin n) : (cell x i).Nonempty :=
  ⟨i,fun _ _ _ _ => Iff.rfl⟩

theorem cell_radius {x : VectorProfile n d} {i j : Fin n} (h : j ∈ cell x i) :
    ‖x i - x j‖ ≤ (n:ℝ) := by
  let u := radial 0 (x i - x j)
  obtain ⟨a,hj,ha,hs⟩ := empty_strip (fun k => ⟪u,x k⟫) j
  have hi := (h u (radial_le _ _) a hs).mpr hj
  have he : ⟪u,x i-x j⟫ = ‖x i - x j‖ := unit_self _
  rw [inner_sub_right] at he
  linarith only [hi,ha,he]

theorem cell_contact (x : VectorProfile n d) (t : ℕ) {i j : Fin n}
    (h : j ∈ listeners 1 (orbit 1 x t) i) : j ∈ cell x i := by
  intro u hu a hs
  have low (k l : Fin n) (he : l ∈ listeners 1 (orbit 1 x t) k)
      (hk : ⟪u,x k⟫ ≤ a) : ⟪u,x l⟫ ≤ a := by
    apply (hs l).resolve_right
    intro hl
    have h₁ := (gap_orbit hu hs t k).1 hk
    have h₂ := (gap_orbit hu hs t l).2 hl
    linarith only [h₁,h₂,projected_edge hu (mem_symm.mp he)]
  exact ⟨low i j h,low j i (mem_symm.mp h)⟩

theorem cell_eq {x : VectorProfile n d} {i j : Fin n} (h : j ∈ cell x i) :
    cell x i = cell x j := by
  ext k
  exact ⟨fun hk u hu a hs => (h u hu a hs).symm.trans (hk u hu a hs),
    fun hk u hu a hs => (h u hu a hs).trans (hk u hu a hs)⟩

def anchor (x : VectorProfile n d) (s : Set (Fin n)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : s.Nonempty then x h.choose else 0

theorem frame_exists (x : VectorProfile n d) : ∃ b, ∀ t : ℕ, frame (orbit 1 x t) b := by
  classical
  refine ⟨fun i => anchor x (cell x i), fun t => ⟨?_,?_⟩⟩
  · intro i
    have h := cell_nonempty x i
    change ‖orbit 1 x t i - anchor x (cell x i)‖ ≤ _
    rw [anchor,dif_pos h]
    have ht := dist_triangle (orbit 1 x t i) (x i) (x h.choose)
    simp only [dist_eq_norm] at ht
    linarith only [ht,displacement x t i,cell_radius h.choose_spec]
  · intro i j hj
    exact congrArg (anchor x) (cell_eq (cell_contact x t hj))

theorem point_move (x b : VectorProfile n d) (i : Fin n) :
    point x b i - point (update 1 x) b i = v x i := by
  rw [point,point,sub_sub_sub_cancel_right,v]

theorem point_edge {x b : VectorProfile n d} (hf : frame x b) {i j : Fin n}
    (h : j ∈ listeners 1 x i) : point x b i - point x b j = x i - x j := by
  rw [point,point,hf.2 i j h,sub_sub_sub_cancel_right]

theorem point_edge_next {x b : VectorProfile n d} (hf : frame x b) {i j : Fin n}
    (h : j ∈ listeners 1 x i) :
    point (update 1 x) b i - point (update 1 x) b j = update 1 x i - update 1 x j := by
  rw [point,point,hf.2 i j h,sub_sub_sub_cancel_right]

#print axioms frame_exists
#print axioms point_move
#print axioms point_edge_next

end HK.Euclidean.HD
end
