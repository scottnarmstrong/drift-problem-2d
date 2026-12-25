module

public import PlanarDrift.Proofs.Density.ShellB.Numbers
public import PlanarDrift.Statements.Density.Auxiliary
public import PlanarDrift.Statements.Density.Suprema
public import PlanarDrift.Statements.Model.Gauge

/-! On the event of Proposition 9.7 the integrand of `Y` is `M_h(a; ŵ)` up to `C g` (§9.3), where
`ŵ` is the solution in `B_d` which is close to `ρ_S`. Here are also the measurability in `a` of the
terms of the integrand and their bounds on the support of `ν`, which give integrability. -/

public section

open MeasureTheory Set Metric
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.DensShellB

/-! ### The weights `ψ_s(· - a)` and the density -/

lemma isAvg_ring (hR : Density.Ring.Stmt) {s : ℝ} (hs : 0 < s) (a : Plane) :
    IsAvg (fun x => ringDensity s (x - a)) a s := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hR.1 s hs
  refine ⟨h1.continuous.comp (by fun_prop), fun x => h2 _, fun x hx => ?_, ?_⟩
  · by_contra h
    rw [mem_closedBall, dist_eq_norm] at hx
    exact hx (h3 _ h).2.le
  · rw [integral_sub_right_eq_self (ringDensity s) a, h4]

lemma density_facts (hD : Gauge.Density.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) :
    Continuous (density η b r) ∧ ∀ y, 0 < density η b r y := by
  obtain ⟨C, hC, h⟩ := hD (η * r)
  obtain ⟨h1, h2, -⟩ := h η r b hη hr le_rfl b.measurable_coe b.norm_value_le
  exact ⟨h1, fun y => (inv_pos.2 (by linarith)).trans_le (h2 y).1⟩

/-- An average with the weight `ψ_s(· - a)` is measurable in `a`. -/
lemma measurable_ring_integral (hR : Density.Ring.Stmt) {s : ℝ} (hs : 0 < s) {f : Plane → ℝ}
    (hf : Continuous f) : Measurable fun a => ∫ x, ringDensity s (x - a) * f x := by
  have h1 := (hR.1 s hs).1.continuous
  have h2 : Continuous (Function.uncurry fun a x : Plane => ringDensity s (x - a) * f x) := by
    unfold Function.uncurry
    fun_prop
  exact h2.stronglyMeasurable.integral_prod_right.measurable

variable {η Q C : ℝ} {j : ℕ}

lemma Num.length_pos (H : Num η Q C j) (hη : 0 < η) (hQ : 0 < Q) : 0 < shellLength η Q j := by
  have := H.le_outer
  have := H.radius_ge.trans H.radius_le
  have h1 := coupling_pos hη hQ (shellOuter η Q j)
  have h2 : 0 < shellOuter η Q j := by linarith
  unfold shellLength
  positivity

lemma measurable_shellLog (hR : Density.Ring.Stmt) (hD : Gauge.Density.Stmt) (H : Num η Q C j)
    (hη : 0 < η) (hQ : 0 < Q) (b : Drift) : Measurable (shellLog η b Q j) :=
  (measurable_ring_integral hR (zero_lt_one.trans_le H.tile_ge)
    (density_facts hD hη.le (H.length_pos hη hQ) b).1).log

/-! ### The octaves lie in `B_d` -/

lemma shellOctave_zero (η Q : ℝ) (j : ℕ) : shellOctave η Q j 0 = shellTile η Q j := by
  simp [shellOctave]

lemma Num.octave_ge (H : Num η Q C j) (i : ℕ) : 1 ≤ shellOctave η Q j i :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) H.tile_ge

lemma Num.octave_le (H : Num η Q C j) {i : ℕ} (hi : i ≤ shellOctaves η Q j) :
    shellOctave η Q j i ≤ shellOctave η Q j (shellOctaves η Q j) :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (zero_le_one.trans H.tile_ge)

/-- `100 s_m ≤ 2 d`. -/
lemma Num.top_le (H : Num η Q C j) :
    100 * shellOctave η Q j (shellOctaves η Q j) ≤ 2 * shellOuter η Q j := by
  have hr' := H.radius_ge.trans H.radius_le
  have h1 : 100 ≤ (shellCoupling η Q j)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) H.pos]; linarith [H.small]
  have h2 : (shellCoupling η Q j ^ 2)⁻¹ = (shellCoupling η Q j)⁻¹ * (shellCoupling η Q j)⁻¹ := by
    rw [sq, mul_inv]
  rw [H.outer, h2]
  have h3 : 0 ≤ (shellCoupling η Q j)⁻¹ * shellRadius η Q (j + 1) := by positivity
  nlinarith [H.top_lt, mul_le_mul_of_nonneg_right h1 h3]

lemma Num.closedBall_subset (H : Num η Q C j) {a : Plane}
    (ha : ‖a‖ ≤ 11 / 10 * shellRadius η Q (j + 1)) {i : ℕ} (hi : i ≤ shellOctaves η Q j) :
    closedBall a (shellOctave η Q j i) ⊆ ball 0 (shellOuter η Q j) := by
  refine closedBall_subset_ball' ?_
  rw [dist_zero_right]
  linarith [H.octave_le hi, H.top_le, H.le_outer, H.radius_ge.trans H.radius_le]

lemma Num.zone_le (H : Num η Q C j) {a : Plane} (ha : a ∈ zone η Q j) :
    ‖a‖ ≤ 11 / 10 * shellRadius η Q (j + 1) := by
  linarith [ha.2, H.radius_ge.trans H.radius_le]

/-! ### The integrand of `Y` on the event -/

/-- The truncation `f̃` of `f` at `± g⁻¹`. -/
@[expose] noncomputable def trunc (η : ℝ) (b : Plane → Plane) (Q : ℝ) (j : ℕ) (a : Plane) : ℝ :=
  max (-(shellCoupling η Q j)⁻¹) (min (shellCoupling η Q j)⁻¹ (shellLog η b Q j a))

/-- What is used of the event for one solution `w = ŵ` in `B_d`, with `K = C g`. -/
structure IsClose (μ : Measure Drift) (η Q K : ℝ) (j : ℕ) (b : Drift) (w : Plane → ℝ) : Prop where
  mem : w ∈ posSols η b (ball 0 (shellOuter η Q j))
  /-- `|f - f₀| ≤ K` for `f₀(a) = log ∫ ψ_h(· - a) ŵ`. -/
  log_close : ∀ a ∈ zone η Q j, |shellLog η b Q j a -
    Real.log (∫ x, ringDensity (shellTile η Q j) (x - a) * w x)| ≤ K
  /-- The truncation has no effect. -/
  trunc_eq : ∀ a ∈ zone η Q j, trunc η b Q j a = shellLog η b Q j a
  /-- `Γ_a^F` is close to `Γ_a(ŵ)`. -/
  local_close : ∀ a ∈ zone η Q j, |logGap (shellTile η Q j) a w -
    localTerm η b (shellFactor η Q j) (shellTile η Q j) a| ≤ 2 * K

variable {μ : Measure Drift} {b : Drift} {CE δ₀ : ℝ}

lemma exists_isClose (hR : Density.Ring.Stmt) (hD : Gauge.Density.Stmt)
    (hV : Density.SolutionRules.Stmt) (hL : Density.LocalTerm.Stmt) (H : Num η Q C j) (hη : 0 < η)
    (hQ : 0 < Q) (hC : CE * Real.log (shellCoupling η Q j)⁻¹ ≤ (shellCoupling η Q j)⁻¹)
    (hT : IsTypicalShell μ η Q CE δ₀ j b) :
    ∃ w, IsClose μ η Q (CE * shellCoupling η Q j) j b w := by
  obtain ⟨w, hw, hρ⟩ := hT.density
  have hh := zero_lt_one.trans_le H.tile_ge
  obtain ⟨p, hp⟩ := hw.1
  have hc := hp.continuousOn
  obtain ⟨d1, d2⟩ := density_facts hD hη.le (H.length_pos hη hQ) b
  have hsub : ∀ a ∈ zone η Q j, closedBall a (shellTile η Q j) ⊆ ball 0 (shellOuter η Q j) :=
    fun a ha => by
      have := H.closedBall_subset (H.zone_le ha) (Nat.zero_le _)
      rwa [shellOctave_zero] at this
  refine ⟨w, hw, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · exact (isAvg_ring hR hh a).abs_log_sub_le hh.le d1.continuousOn (hc.mono (hsub a ha))
      (fun x _ => d2 x) (fun x hx => hw.2 x (hsub a ha hx)) fun x hx => hρ x (hsub a ha hx)
  · have h1 := abs_le.1 ((hT.log_le a (H.zone_le ha)).trans hC)
    rw [trunc, min_eq_right h1.2, max_eq_right h1.1]
  · obtain ⟨w', hw', e⟩ := hL.2.1 η (shellFactor η Q j) (shellTile η Q j) b a hη H.factor_ge hh
      b.measurable_coe b.norm_value_le
    obtain ⟨p', hp'⟩ := hw'.1
    have hF : shellTile η Q j < shellFactor η Q j * shellTile η Q j := by
      nlinarith [H.factor_ge]
    have hsub' : closedBall a (shellTile η Q j) ⊆
        ball a (shellFactor η Q j * shellTile η Q j) := closedBall_subset_ball hF
    have hw'' : w ∈ posSols η b (ball a (shellFactor η Q j * shellTile η Q j)) :=
      (hV η b b.measurable_coe b.norm_value_le _ isOpen_ball).2.1 _
        (H.ball_subset (H.zone_le ha)) isOpen_ball w hw
    have hr := hT.ratio_tile a (H.zone_le ha) w hw'' w' hw'
    have h0 : a ∈ closedBall a (shellTile η Q j) := mem_closedBall_self hh.le
    have h1 := hL.1 (shellTile η Q j) a w w'
      (Real.log (w a / w' a) - CE * shellCoupling η Q j)
      (Real.log (w a / w' a) + CE * shellCoupling η Q j) hh (hc.mono (hsub a ha))
      (hp'.continuousOn.mono hsub') (fun x hx => ⟨hw.2 x (hsub a ha hx), hw'.2 x (hsub' hx)⟩)
      fun x hx => by
        have := abs_le.1 (hr x (ball_subset_closedBall hx) a h0)
        constructor <;> linarith [this.1, this.2]
    rw [e]
    exact h1.trans (by linarith)

variable {K : ℝ} {w : Plane → ℝ}

lemma IsClose.continuousOn (h : IsClose μ η Q K j b w) :
    ContinuousOn w (ball 0 (shellOuter η Q j)) := by
  obtain ⟨p, hp⟩ := h.mem.1
  exact hp.continuousOn

lemma Num.ring_subset (H : Num η Q C j) : ring η Q j ⊆ ball 0 (shellOuter η Q j) :=
  H.ring_subset_shell.trans H.shell_subset

/-- The integrand of `Y` is close to `M_h(a; ŵ)`, §9.3. -/
lemma IsClose.integrand (h : IsClose μ η Q K j b w) {a : Plane} (ha : a ∈ zone η Q j) :
    |(trunc η b Q j a - localTerm η b (shellFactor η Q j) (shellTile η Q j) a) -
      logMean (shellTile η Q j) a w| ≤ 3 * K := by
  have h1 := h.log_close a ha
  have h2 := h.local_close a ha
  rw [h.trunc_eq a ha]
  rw [logGap, abs_le] at h2
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma abs_trunc_le (H : Num η Q C j) (b : Drift) (a : Plane) :
    |trunc η b Q j a| ≤ (shellCoupling η Q j)⁻¹ := by
  have h0 := inv_pos.2 H.pos
  rw [trunc, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma integrable_trunc (hR : Density.Ring.Stmt) (hD : Gauge.Density.Stmt)
    (hW : Density.ShellWeight.Stmt) (H : Num η Q C j) (hη : 0 < η) (hQ : 0 < Q) (b : Drift) :
    Integrable fun a => shellWeight η Q j a * trunc η b Q j a :=
  (isWeight_shell hW H).integrable (F := trunc η b Q j)
    (measurable_const.max (measurable_const.min (measurable_shellLog hR hD H hη hQ b)))
    (fun _ _ => rfl) fun a _ => abs_trunc_le H b a

lemma integrable_logMean (hW : Density.ShellWeight.Stmt) (H : Num η Q C j)
    (hc : ContinuousOn w (ring η Q j)) (hpos : ∀ x ∈ ring η Q j, 0 < w x) :
    Integrable fun a => shellWeight η Q j a * logMean (shellTile η Q j) a w := by
  obtain ⟨F, M, hF, h⟩ := logMean_facts (isCompact_ring η Q j) (zero_lt_one.trans_le H.tile_ge)
    (fun a ha => H.closedBall_subset_ring ha) hc hpos
  exact (isWeight_shell hW H).integrable hF (fun a ha => (h a ha).1) fun a ha => (h a ha).2

/-- `ν(a) Γ_a^F` is integrable on the event. -/
lemma IsClose.integrable_local (hL : Density.LocalTerm.Stmt) (hW : Density.ShellWeight.Stmt)
    (H : Num η Q C j) (hη : 0 < η) (h : IsClose μ η Q K j b w) :
    Integrable fun a => shellWeight η Q j a *
      localTerm η b (shellFactor η Q j) (shellTile η Q j) a := by
  have hh := zero_lt_one.trans_le H.tile_ge
  obtain ⟨F, M, hF, hM⟩ := logMean_facts (isCompact_ring η Q j) hh
    (fun a ha => H.closedBall_subset_ring ha) (h.continuousOn.mono H.ring_subset)
    fun x hx => h.mem.2 x (H.ring_subset hx)
  have hm : Measurable fun a : Plane => localTerm η b (shellFactor η Q j) (shellTile η Q j) a :=
    Measurable.of_uncurry_right (y := b)
      (f := fun (a : Plane) (b : Drift) => localTerm η b (shellFactor η Q j) (shellTile η Q j) a)
      (hL.2.2.2 η (shellFactor η Q j) (shellTile η Q j) hη H.factor_ge hh).2
  refine (isWeight_shell hW H).integrable (M := (shellCoupling η Q j)⁻¹ + M + 3 * K) hm
    (fun _ _ => rfl) fun a ha => ?_
  have h1 := abs_le.1 (h.integrand ha)
  have h2 := abs_le.1 (abs_trunc_le H b a)
  have h3 := abs_le.1 (hM a ha).2
  exact abs_le.2 ⟨by linarith [h1.2, h2.1, h3.1], by linarith [h1.1, h2.2, h3.2]⟩

lemma shellModel_eq (b : Drift) : shellModel η b Q j = ∫ a, shellWeight η Q j a *
    (trunc η b Q j a - localTerm η b (shellFactor η Q j) (shellTile η Q j) a) := rfl

lemma IsClose.integrable_integrand (hR : Density.Ring.Stmt) (hD : Gauge.Density.Stmt)
    (hL : Density.LocalTerm.Stmt) (hW : Density.ShellWeight.Stmt) (H : Num η Q C j) (hη : 0 < η)
    (hQ : 0 < Q) (h : IsClose μ η Q K j b w) : Integrable fun a => shellWeight η Q j a *
      (trunc η b Q j a - localTerm η b (shellFactor η Q j) (shellTile η Q j) a) := by
  simp only [mul_sub]
  exact (integrable_trunc hR hD hW H hη hQ b).sub (h.integrable_local hL hW H hη)

end PlanarDrift.DensShellB
