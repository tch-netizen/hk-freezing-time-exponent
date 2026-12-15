import Challenge
import Exponent
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace HK

variable {n N : ℕ} {R z : ℝ} {x : Profile n}

/-- Extend the original list of opinions by copies of z. -/
noncomputable def pad (N : ℕ) (z : ℝ) (x : Profile n) : Profile N :=
  fun i => if hi : i.val < n then x ⟨i.val, hi⟩ else z

theorem pad_old (hN : n ≤ N) (z : ℝ) (x : Profile n) (i : Fin n) :
    pad N z x (Fin.castLE hN i) = x i := by
  simp [pad, i.isLt]

private theorem pad_degree_pos (hR : 0 < R) (x : Profile n) (i : Fin n) :
    0 < ((neighbors R x i).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, by simp [neighbors, hR.le]⟩)

private theorem pad_separation (hR : 0 < R) (hz : ∀ i, x i + R < z) (i : Fin n) :
    step R x i + R < z := by
  rw [← lt_sub_iff_add_lt, step, div_lt_iff₀ (pad_degree_pos hR x i),
    mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_lt_sum_of_nonempty ⟨i, by simp [neighbors, hR.le]⟩
  exact fun j _ => lt_sub_iff_add_lt.mpr (hz j)

private theorem pad_step_old (hN : n ≤ N) (hz : ∀ i, x i + R < z) (i : Fin n) :
    step R (pad N z x) (Fin.castLE hN i) = step R x i := by
  let e : Fin n ↪ Fin N :=
    ⟨Fin.castLE hN, fun _ _ h => Fin.ext (congrArg (fun j : Fin N => j.val) h)⟩
  have he (j : Fin n) : pad N z x (e j) = x j := pad_old hN z x j
  have hset : neighbors R (pad N z x) (Fin.castLE hN i) = (neighbors R x i).map e := by
    ext b
    rw [Finset.mem_map]
    constructor
    · intro hb
      have hb' := (Finset.mem_filter.mp hb).2
      rw [pad_old hN z x i] at hb'
      by_cases h : b.val < n
      · refine ⟨⟨b.val, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa only [pad, dif_pos h] using hb'
      · rw [pad, dif_neg h] at hb'
        linarith only [hz i, (abs_sub_le_iff.mp hb').1]
    · rintro ⟨j, hj, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [he j, pad_old hN z x i]
      exact (Finset.mem_filter.mp hj).2
  rw [step, hset, Finset.card_map, Finset.sum_map, step]
  simp only [he]

/-- If z is more than one radius above all old opinions, the old
neighbourhoods are preserved and the added block stays fixed. -/
theorem step_pad (hN : n ≤ N) (hR : 0 < R) (hz : ∀ i, x i + R < z) :
    step R (pad N z x) = pad N z (step R x) := by
  funext b
  by_cases hb : b.val < n
  · change step R (pad N z x) (Fin.castLE hN ⟨b.val, hb⟩) =
      pad N z (step R x) (Fin.castLE hN ⟨b.val, hb⟩)
    rw [pad_step_old hN hz, pad_old]
  · have hnew (y : Profile n) : pad N z y b = z := by simp [pad, hb]
    rw [hnew, step, div_eq_iff (pad_degree_pos hR _ b).ne', mul_comm,
      ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hj' : j.val < n
    · have hdist := (Finset.mem_filter.mp hj).2
      rw [hnew, pad, dif_pos hj'] at hdist
      linarith only [hz ⟨j.val, hj'⟩, (abs_sub_le_iff.mp hdist).2]
    · simp [pad, hj']

/-- Padding commutes with every round of the frozen trajectory. -/
theorem trajectory_pad (hN : n ≤ N) (hR : 0 < R) (hz : ∀ i, x i + R < z) (t : ℕ) :
    trajectory R (pad N z x) t = pad N z (trajectory R x t) := by
  have sep : ∀ s i, trajectory R x s i + R < z := by
    intro s
    induction s with
    | zero => exact hz
    | succ s ih => exact pad_separation hR ih
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trajectory, ih, step_pad hN hR (sep t), trajectory]

theorem frozenAt_pad (hN : n ≤ N) (hR : 0 < R) (hz : ∀ i, x i + R < z) (t : ℕ) :
    FrozenAt R (pad N z x) t ↔ FrozenAt R x t := by
  unfold FrozenAt
  rw [trajectory_pad hN hR hz, trajectory_pad hN hR hz]
  constructor
  · intro ht
    funext i
    simpa only [pad_old] using congrFun ht (Fin.castLE hN i)
  · exact congrArg (pad N z)

/-- An instance with a specified first freezing time can be extended
to every larger population at exactly the same confidence radius. -/
theorem pad_first {T : ℕ} (hn : 0 < n) (hN : n ≤ N) (hR : 0 < R)
    (ht : FirstFreeze R x T) : ∃ y : Profile N, FirstFreeze R y T := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ x
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let z := x a + 2*R
  have hz (i : Fin n) : x i + R < z := by
    dsimp [z]
    linarith only [ha i (Finset.mem_univ i), hR]
  exact ⟨pad N z x, (frozenAt_pad hN hR hz T).mpr ht.1,
    fun t hlt hf => ht.2 t hlt ((frozenAt_pad hN hR hz t).mp hf)⟩

#print axioms pad_old
#print axioms step_pad
#print axioms trajectory_pad
#print axioms frozenAt_pad
#print axioms pad_first

end HK
