import Challenge
import PulseCap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
One-step comparisons from sections 3 and 4 of CUBIC_ARGUMENT.md.
F is a pressure, M is a site mass times the total mass heard there.
S is a sum of those M values up to the anchor. On the unswitched pad,
U is cumulative gap deviation and V is the comparison sequence.
-/

namespace HK.Wire

variable {m q B a b c d M N F G X Y L R S T ρ : ℝ}

/-- Consecutive pressures in the lower comparison give the same velocity
at each intervening site. Increasing the tail mass lowers the comparison. -/
theorem lower_slope (hM : 0 < M) (hr : 0 ≤ ρ) (hs : S ≤ T) :
    ((q-ρ*S) - (q-ρ*(M+S)))/M = ρ ∧ q-ρ*T ≤ q-ρ*S := by
  constructor
  · rw [div_eq_iff hM.ne']
    ring
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left hs hr) _

#print axioms lower_slope

theorem lower_initial (hm : 0 < m) (hlo : m ≤ 2*q*S) (hhi : 2*q*S ≤ B*m) :
    q-B/m ≤ q-(2*q/m^2)*S ∧ q-(2*q/m^2)*S ≤ q-1/m := by
  have he : (2*q/m^2)*S = (2*q*S)/m^2 := by ring
  rw [he]
  constructor <;> apply sub_le_sub_left
  · rw [div_le_div_iff₀ (by positivity) hm]
    linarith only [mul_le_mul_of_nonneg_right hhi hm.le]
  · rw [div_le_div_iff₀ hm (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hlo hm.le]

#print axioms lower_initial

/-- An ordinary gap has stiffness l*r. Both endpoints hear at least l+r. -/
theorem pressure_coefficients {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hm : l*(l+r) ≤ M) (hn : r*(l+r) ≤ N) :
    l*r/M + l*r/N ≤ 1 := by
  have he : l*r/(l*(l+r)) + l*r/(r*(l+r)) = 1 := by
    field_simp
    ring
  exact (add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) hm)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hn)).trans_eq he

#print axioms pressure_coefficients

/-- The left neighbour pressure is zero at the loaded endpoint. -/
noncomputable def pressureStep (a M N X F G : ℝ) : ℝ :=
  F + a*((G-F)/N - (F-X)/M)

theorem pressure_mono (ha : 0 ≤ a) (hm : 0 < M) (hn : 0 < N)
    (hw : a/M + a/N ≤ 1) (hx : X ≤ Y) (hf : F ≤ L) (hg : G ≤ R) :
    pressureStep a M N X F G ≤ pressureStep a M N Y L R := by
  have he (x f g : ℝ) :
      pressureStep a M N x f g = a/M*x + (1-(a/M+a/N))*f + a/N*g := by
    unfold pressureStep
    ring
  rw [he, he]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
    (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hw)))
    (mul_le_mul_of_nonneg_left hg (by positivity))

#print axioms pressure_mono

theorem lower_ordinary (ha : 0 ≤ a) (hm : 0 < M) (hn : 0 < N)
    (hw : a/M + a/N ≤ 1) (hx : L-ρ*M ≤ X) (hf : L ≤ F) (hg : L+ρ*N ≤ G) :
    L ≤ pressureStep a M N X F G := by
  refine le_trans ?_ (pressure_mono ha hm hn hw hx hf hg)
  simp [pressureStep, hm.ne', hn.ne']

#print axioms lower_ordinary

theorem lower_endpoint (hm : 0 < m) (hq : 0 < q)
    (hl : L ≤ q) (hf : L ≤ F) (hg : L+(2*q/m^2)*(m+q+1) ≤ G) :
    L ≤ pressureStep m (m*(m+1)) (m+q+1) 0 F G := by
  have hw := pressure_coefficients hm (show (0:ℝ) < 1 by exact one_pos)
    (M := m*(m+1)) (N := m+q+1) le_rfl (by linarith only [hq])
  rw [mul_one] at hw
  refine lower_ordinary hm.le (by positivity) (by positivity) hw ?_ hf hg
  have he : 2*q/m^2 * (m*(m+1)) = 2*q + 2*q/m := by
    field_simp
    ring
  linarith only [he, hl, hq, div_nonneg (by positivity : 0 ≤ 2*q) hm.le]

#print axioms lower_endpoint

/-- On a coupled pair the centre site's M is c*(c+2), and each
of the two singleton sites has M equal to c+d+2. -/
theorem lower_pulse (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : R = L+ρ*(c*(c+2)))
    (hx : L-ρ*(c+d+2) ≤ X) (hf : L ≤ F) (hg : R ≤ G) (hy : R+ρ*(c+d+2) ≤ Y) :
    L ≤ pulseRow c d X F G Y ∧ R ≤ pulseRow c d Y G F X := by
  constructor
  · refine le_trans ?_ (pulse_mono hc hd hx hf hg hy)
    apply le_of_eq
    rw [hs, pulseRow]
    field_simp
    ring
  · refine le_trans ?_ (pulse_mono hc hd hy hg hf hx)
    apply le_of_eq
    rw [hs, pulseRow]
    field_simp
    ring

#print axioms lower_pulse

/-- The explicit pressure floor at the first two gaps excludes the
extra link across both and supplies a positive endpoint speed. -/
theorem endpoint_floor (hq : 0 < q) (hm : q+1 ≤ m)
    (hf : q-(q^2/2)/m ≤ F) (hg : q-(q^2/2)/m ≤ G) :
    1 < F/m + G/q ∧ q/(2*m^2) ≤ F/(m*(m+1)) := by
  have hp : 0 < m := by linarith only [hq, hm]
  constructor
  · refine lt_of_lt_of_le ?_ (add_le_add (div_le_div_of_nonneg_right hf hp.le)
      (div_le_div_of_nonneg_right hg hq.le))
    have he : (q-(q^2/2)/m)/m + (q-(q^2/2)/m)/q = 1 + q*(m-q)/(2*m^2) := by
      field_simp
      ring
    rw [he]
    have hd : 0 < m-q := by linarith only [hm]
    exact lt_add_of_pos_right _ (by positivity)
  · refine le_trans ?_ (div_le_div_of_nonneg_right hf (by positivity : 0 ≤ m*(m+1)))
    have he : (q-(q^2/2)/m)/(m*(m+1)) - q/(2*m^2) =
        q*(m-q-1)/(2*m^2*(m+1)) := by
      field_simp
      ring
    apply sub_nonneg.mp
    rw [he]
    have hd : 0 ≤ m-q-1 := by linarith only [hm]
    positivity

#print axioms endpoint_floor

/-- End geometry of the prescribed initial gaps. -/
theorem initial_end (hq : 2 ≤ q) (hm : q+1 ≤ m) :
    let f := q-1/m
    (0 < f/m ∧ f/m < 1) ∧ (0 < f/q ∧ f/q < 1) ∧ 1 < f/m + f/q := by
  have hqp : 0 < q := by linarith only [hq]
  have hp : 0 < m := by linarith only [hm, hq]
  have hs : 1/m ≤ 1 := (div_le_iff₀ hp).mpr (by linarith only [hm, hq])
  have hf : 0 < q-1/m := by linarith only [hs, hq]
  have hh : q-1/m < q := sub_lt_self _ (by positivity)
  have hb : q-(q^2/2)/m ≤ q-1/m := sub_le_sub_left
    (div_le_div_of_nonneg_right (by nlinarith only [hq]) hp.le) _
  exact ⟨⟨div_pos hf hp, (div_lt_one hp).mpr (by linarith only [hm, hh])⟩,
    ⟨div_pos hf hqp, (div_lt_one hqp).mpr hh⟩, (endpoint_floor hqp hm hb hb).1⟩

#print axioms initial_end

/-- A prefix of gap deviations advances by the difference of the two
velocities at its ends, for any fixed choice of reference lengths. -/
theorem prefix_telescopes (g g' v ref : ℕ → ℝ) (i : ℕ)
    (hv : ∀ j, j ≤ i → g' j = g j + v (j+1) - v j) :
    (∑ j ∈ Finset.range (i+1), (g' j - ref j)) =
      (∑ j ∈ Finset.range (i+1), (g j - ref j)) + v (i+1) - v 0 := by
  induction i with
  | zero =>
    simp [Finset.sum_range_succ, hv 0 le_rfl]
    ring
  | succ i ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := i+1) (f := fun j => g j - ref j)]
    rw [ih (fun j hj => hv j (Nat.le_succ_of_le hj)), hv (i+1) le_rfl]
    ring

#print axioms prefix_telescopes

/-- M at the site between gaps of stiffness a and b, hearing both
neighbours, leaves a nonnegative weight for the site's own value. -/
theorem prefix_coefficients {l w r : ℝ} (hl : 0 ≤ l) (hw : 0 < w) (hr : 0 ≤ r)
    (ha : a = l*w) (hb : b = w*r) (hM : w*(l+w+r) ≤ M) :
    0 ≤ a ∧ 0 ≤ b ∧ 0 < M ∧ 0 ≤ M-a-b := by
  rw [ha, hb]
  exact ⟨by positivity, by positivity, lt_of_lt_of_le (by positivity) hM,
    by linarith only [hM, sq_nonneg w]⟩

#print axioms prefix_coefficients

variable {U₀ U₁ U₂ U' V₀ V₁ V₂ v₀ vₛ : ℝ}

/-- The slope prescription also applies at i=1 since V₀=0 and
V₁=−B/m². The running mass sum then starts at zero. -/
theorem prefix_slope
    (hl : a*(V₁-V₀) = -q*B/m^2 + vₛ*S)
    (hr : b*(V₂-V₁) = -q*B/m^2 + vₛ*(S+M)) :
    b*(V₂-V₁) - a*(V₁-V₀) = vₛ*M := by
  rw [hl, hr]
  ring

#print axioms prefix_slope

theorem prefix_step (hm : 0 < M) (hf : F = q + a*(U₁-U₀))
    (hg : G = q + b*(U₂-U₁)) (hu : U' = U₁ + (G-F)/M - v₀)
    (hv : b*(V₂-V₁) - a*(V₁-V₀) = vₛ*M) :
    U'-V₁ =
      (a*(U₀-V₀) + (M-a-b)*(U₁-V₁) + b*(U₂-V₂))/M + vₛ - v₀ := by
  rw [hu, hf, hg]
  field_simp
  linarith only [hv]

#print axioms prefix_step

theorem prefix_upper (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 < M) (hw : 0 ≤ M-a-b)
    (hf : F = q + a*(U₁-U₀)) (hg : G = q + b*(U₂-U₁))
    (hu : U' = U₁ + (G-F)/M - v₀) (hv : b*(V₂-V₁) - a*(V₁-V₀) = vₛ*M)
    (h₀ : U₀ ≤ V₀) (h₁ : U₁ ≤ V₁) (h₂ : U₂ ≤ V₂) (hs : vₛ ≤ v₀) :
    U' ≤ V₁ := by
  apply sub_nonpos.mp
  rw [prefix_step hm hf hg hu hv, add_sub_assoc]
  refine add_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hm.le) (sub_nonpos.mpr hs)
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr h₀))
    (mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr h₁)))
    (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr h₂))

#print axioms prefix_upper

/-- At zero the two coefficients before subtracting the endpoint
velocity are 1/(m+q+1) and q/(m+q+1). -/
theorem prefix_endpoint (hm : 0 < m) (hq : 0 < q)
    (hf : F = q + m*U₀) (hg : G = q + q*(U₁-U₀))
    (hu : U' = U₀ + (G-F)/(m+q+1) - v₀)
    (h₀ : U₀ ≤ 0) (h₁ : U₁ ≤ 0) (hv : 0 ≤ v₀) :
    U' = (U₀+q*U₁)/(m+q+1) - v₀ ∧ U' ≤ 0 := by
  have he : U' = (U₀+q*U₁)/(m+q+1) - v₀ := by
    rw [hu, hf, hg]
    field_simp
    ring
  refine ⟨he, ?_⟩
  rw [he]
  apply sub_nonpos.mpr
  exact (div_nonpos_of_nonpos_of_nonneg
    (add_nonpos h₀ (mul_nonpos_of_nonneg_of_nonpos hq.le h₁)) (by positivity)).trans hv

#print axioms prefix_endpoint

/-- The floor at gap zero and the upper comparison at gap one keep
the second gap within range. Equality is allowed. -/
theorem endpoint_connected (hm : 0 < m) (hq : 0 < q)
    (hf : F = q+m*U₀) (hg : G = q+q*(U₁-U₀))
    (hfloor : q-B/m ≤ F) (hu : U₁ ≤ -B/m^2) :
    -B/m^2 ≤ U₀ ∧ G/q ≤ 1 := by
  have he : m*(-B/m^2) = -(B/m) := by field_simp; ring
  have hl : -B/m^2 ≤ U₀ := le_of_mul_le_mul_left (by linarith only [hf, hfloor, he]) hm
  refine ⟨hl, (div_le_iff₀ hq).mpr ?_⟩
  linarith only [hg, mul_le_mul_of_nonneg_left (hu.trans hl) hq.le]

#print axioms endpoint_connected

/- For the next three estimates, index j corresponds to the slope from
V j to V (j+1). Thus A 0 = q and T 0 = 0 for the initial slope. -/

private theorem slope_budget (hq : 0 < q) (hm : 0 < m) (hb : 0 ≤ B)
    (ha : q ≤ a) (hs : 0 ≤ S) (ht : a*Y = -q*B/m^2 + q/(2*m^2)*S) :
    0 ≤ Y+B/m^2 := by
  apply nonneg_of_mul_nonneg_right _ (hq.trans_le ha)
  rw [mul_add, ht]
  have he : -q*B/m^2 = -(q*(B/m^2)) := by ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ B/m^2),
    mul_nonneg (by positivity : 0 ≤ q/(2*m^2)) hs]

theorem prefix_minimum {V A T : ℕ → ℝ} {i K : ℕ}
    (hq : 0 < q) (hm : 0 < m) (hb : 0 ≤ B) (hk : 2*B ≤ K)
    (hzero : V 0 = 0) (ha : ∀ j < i, q ≤ A j) (ht : ∀ j < i, (j:ℝ) ≤ T j)
    (hs : ∀ j < i, A j*(V (j+1)-V j) = -q*B/m^2 + q/(2*m^2)*T j) :
    -((min i K:ℕ):ℝ)*(B/m^2) ≤ V i := by
  induction i with
  | zero => simp [hzero]
  | succ i ih =>
    have hold := ih (fun j hj => ha j (by omega)) (fun j hj => ht j (by omega))
      (fun j hj => hs j (by omega))
    have hai := ha i (by omega)
    have hti := ht i (by omega)
    have hsi := hs i (by omega)
    by_cases hi : i < K
    · rw [min_eq_left hi.le] at hold
      rw [min_eq_left (show i+1 ≤ K by omega), Nat.cast_succ]
      have hlow := slope_budget hq hm hb hai ((Nat.cast_nonneg i).trans hti) hsi
      linarith only [hold, hlow]
    · rw [min_eq_right (show K ≤ i by omega)] at hold
      rw [min_eq_right (show K ≤ i+1 by omega)]
      refine hold.trans (sub_nonneg.mp ?_)
      apply nonneg_of_mul_nonneg_right _ (hq.trans_le hai)
      rw [hsi]
      have hlarge : 2*B ≤ T i := (hk.trans (Nat.cast_le.mpr (le_of_not_gt hi))).trans hti
      have he : q/(2*m^2)*(2*B) = -(-q*B/m^2) := by ring
      linarith only [he, mul_le_mul_of_nonneg_left hlarge (by positivity : 0 ≤ q/(2*m^2))]

#print axioms prefix_minimum

/-- A size condition ensuring that the initial deficit at gap one covers
all negative slopes of V and the small positive errors in the later gaps. -/
theorem prefix_initial {V A T U : ℕ → ℝ} {i K : ℕ}
    (hq : 0 < q) (hm : 0 < m) (hb : 0 ≤ B) (hk : 2*B ≤ K)
    (hzero : V 0 = 0) (ha : ∀ j < i, q ≤ A j) (ht : ∀ j < i, (j:ℝ) ≤ T j)
    (hs : ∀ j < i, A j*(V (j+1)-V j) = -q*B/m^2 + q/(2*m^2)*T j)
    (hi : 1 ≤ i) (hstart : U 1 ≤ -1/(m*q))
    (hu : ∀ j, 1 ≤ j → j < i → U (j+1)-U j ≤ 1/(q*m^2))
    (hsize : (i:ℝ) + q*B*K ≤ m) : U i ≤ V i := by
  have hl := prefix_minimum hq hm hb hk hzero ha ht hs
  have hmin : ((min i K:ℕ):ℝ) ≤ K := Nat.cast_le.mpr (min_le_right _ _)
  have hupp : U i ≤ -1/(m*q) + (i:ℝ)*(1/(q*m^2)) := by
    clear ha ht hs hsize hl hmin
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases hz : i = 0
      · subst i
        exact hstart.trans (le_add_of_nonneg_right (by positivity))
      · have hprev := ih (by omega) (fun j hj hj' => hu j hj (by omega))
        rw [Nat.cast_succ]
        linarith only [hprev, hu i (by omega) (by omega)]
  have he : -1/(m*q) + (i:ℝ)*(1/(q*m^2)) = ((i:ℝ)-m)/(q*m^2) := by
    field_simp
    ring
  rw [he] at hupp
  refine hupp.trans (le_trans ?_ hl)
  rw [div_le_iff₀ (by positivity)]
  have he' : -((min i K:ℕ):ℝ)*(B/m^2)*(q*m^2) = -(q*B*((min i K:ℕ):ℝ)) := by
    field_simp
    ring
  rw [he']
  linarith only [hsize, mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ q*B)]

#print axioms prefix_initial

/-- Each selected pad gap has stiffness d and at least p/2 earlier
or current sites contributing d² each to its running mass. -/
theorem prefix_terminal {V A T : ℕ → ℝ} {J : ℕ} {p : ℝ} {H : Finset ℕ}
    (hq : 0 < q) (hm : 0 < m) (hb : 0 ≤ B) (hd : 0 < d) (hp : 0 ≤ p)
    (hzero : V 0 = 0) (ha : ∀ j < J, q ≤ A j) (ht : ∀ j < J, 0 ≤ T j)
    (hs : ∀ j < J, A j*(V (j+1)-V j) = -q*B/m^2 + q/(2*m^2)*T j)
    (hsub : H ⊆ Finset.range J) (hcard : p/2 ≤ (H.card:ℝ))
    (hpad : ∀ j ∈ H, A j = d ∧ d^2*p/2 ≤ T j) :
    q*d*p^2/(8*m^2) - (J:ℝ)*(B/m^2) ≤ V J := by
  let f := fun j : ℕ => V (j+1)-V j + B/m^2
  have hlow : ∀ j ∈ H, q*d*p/(4*m^2) ≤ f j := by
    intro j hj
    have hj' := Finset.mem_range.mp (hsub hj)
    obtain ⟨he, hl⟩ := hpad j hj
    have hsj := hs j hj'
    have haj := ha j hj'
    rw [he] at hsj haj
    apply le_of_mul_le_mul_left _ hd
    dsimp only [f]
    rw [mul_add, hsj]
    have hprod : d*(q*d*p/(4*m^2)) = q/(2*m^2)*(d^2*p/2) := by ring
    have hneg : -q*B/m^2 = -(q*(B/m^2)) := by ring
    rw [hprod, hneg]
    linarith only [mul_le_mul_of_nonneg_right haj (by positivity : 0 ≤ B/m^2),
      mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ q/(2*m^2))]
  have hmass : p/2*(q*d*p/(4*m^2)) ≤ ∑ j ∈ Finset.range J, f j := by
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum hlow).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro j hj _
    have hj' := Finset.mem_range.mp hj
    exact slope_budget hq hm hb (ha j hj') (ht j hj') (hs j hj')
  dsimp only [f] at hmass
  rw [Finset.sum_add_distrib, Finset.sum_range_sub, hzero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hmass
  have he : q*d*p^2/(8*m^2) = p/2*(q*d*p/(4*m^2)) := by ring
  rw [he]
  linarith only [hmass]

#print axioms prefix_terminal

/-- At the exact pad scale used by the integer family the terminal
estimate is strictly larger than the proposed positive excess budget. -/
theorem prefix_terminal_scale {p J Z : ℝ}
    (hq : 100000000 ≤ q) (hp : 100 ≤ p) (hm : m = 1000*q*p)
    (hd : d = 3*q/2) (hb : B = q^2/2) (hj : J ≤ 3*p)
    (hz : q*d*p^2/(8*m^2) - J*(B/m^2) ≤ Z) : 2/q < Z := by
  have hqp : 0 < q := by linarith only [hq]
  have hpp : 0 < p := by linarith only [hp]
  have he : q*d*p^2/(8*m^2) = 3/16000000 := by
    rw [hd, hm]
    field_simp
    ring
  have herr : J*(B/m^2) ≤ 3/200000000 := by
    rw [hb, hm]
    refine (mul_le_mul_of_nonneg_right hj (by positivity)).trans ?_
    have he' : 3*p*(q^2/2/(1000*q*p)^2) = 3/(2000000*p) := by
      field_simp
      ring
    rw [he']
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hp])
  have hsmall : 2/q ≤ 2/100000000 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hq
  linarith only [hz, he, herr, hsmall]

#print axioms prefix_terminal_scale

end HK.Wire
