module

public import PlanarDrift.Proofs.Flow.Steps.LocalField
public import PlanarDrift.Proofs.Flow.Steps.Representation
public import PlanarDrift.Statements.Model.Continuity
public import PlanarDrift.Proofs.Flow.Units.Dilate

/-! For `Flow.LengthOne.Stmt` (`u.s7.lengthone`, §7.8): the first component `b₀(y)` of the
drift and the function `b(y)·∇(𝖯_1 b₀)(y)` are bounded functions of the drift and the point which
commute with shifts, and the drift outside `B_m(y)` changes them by at most `K e^{-cm}`. The paper
proves the last point by a contraction in a weighted norm; here it is `Gauge.Local.Stmt` for a fixed
function, and `Resolvent.Solves.Stmt` for the change of the function `b₀`. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace
open PlanarDrift.FlowUnits (shift_apply)

namespace PlanarDrift.FlowOne

/-! ### Values of a drift at a point -/

private theorem average_eq (b : Drift) (x : Plane) (n : ℕ) :
    b.average x n = ⨍ y in Metric.closedBall x (1 / ((n : ℝ) + 1)), b y :=
  average_congr (ae_restrict_of_ae b.value_ae_eq.symm)

private theorem value_congr {b c : Drift} {x x' : Plane}
    (h : b.average x =ᶠ[atTop] c.average x') : b x = c x' := by
  have h2 : (∃ v, Tendsto (b.average x) atTop (𝓝 v)) ↔ ∃ v, Tendsto (c.average x') atTop (𝓝 v) :=
    exists_congr fun v => tendsto_congr' h
  have h3 : limUnder atTop (b.average x) = limUnder atTop (c.average x') := by
    rw [limUnder, limUnder, map_congr h]
  change b.value x = c.value x'
  classical
  unfold Drift.value
  exact if_congr h2 h3 rfl

private theorem value_cut (b : Drift) (x : Plane) {m : ℝ} (hm : 0 < m) :
    Drift.cut (Metric.ball x m) b x = b x := by
  refine value_congr ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hm] with n hn
  rw [average_eq, average_eq]
  refine average_congr ?_
  filter_upwards [ae_restrict_of_ae (Drift.cut_ae_eq b
      (Metric.isOpen_ball (x := x) (ε := m)).measurableSet),
    ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y h1 h2
  rw [h1, indicator_of_mem (Metric.closedBall_subset_ball hn h2)]

/-! ### Shifts and differences of `𝖯_1 b₀` -/

theorem mean_shift (hA : Resolvent.Affine.Stmt) (η : ℝ) (z : Plane) (b : Drift) (x : Plane) :
    mean η (Drift.shift z b) x = mean η b (x + z) := by
  have hb := b.measurable_coe
  have h1 := (hA η 1 1 b (fun y => b (z + y)) (LinearIsometryEquiv.refl ℝ Plane) z one_pos one_pos
    hb b.norm_value_le
    (by simp only [LinearIsometryEquiv.coe_refl, id_eq, one_smul]; rfl)).2 x
  simp only [LinearIsometryEquiv.coe_refl, id_eq, one_smul, one_mul, div_one] at h1
  have h2 : (Drift.shift z b : Plane → Plane) =ᵐ[volume] fun y => b (z + y) := by
    filter_upwards [Drift.shift_ae_eq b z] with y hy
    rw [hy, add_comm]
  have h3 : resolventLaw η (fun y => b (z + y)) 1 x ≪ volume := by
    unfold resolventLaw green
    exact (withDensity_absolutelyContinuous _ _).smul_left _
  simp only [mean, resolventMean]
  rw [add_comm x z, h1, integral_map (by fun_prop) (measurable_coord hb).aestronglyMeasurable,
    resolventLaw_congr h2]
  exact integral_congr_ae (h3.ae_le (h2.mono fun y hy => congrArg (fun v : Plane => v 0) hy))

theorem transport_shift (hA : Resolvent.Affine.Stmt) (η : ℝ) (z : Plane) (b : Drift) (y : Plane) :
    transport η (Drift.shift z b) y = transport η b (y + z) := by
  have h : mean η (Drift.shift z b) = fun x => mean η b (x + z) :=
    funext (mean_shift hA η z b)
  simp only [transport, shift_apply, h, gradient, fderiv_comp_add_right]

/-- `∇(𝖯_1 b₀)(y)` depends on the drift outside `B_m(y)` only through a term `K e^{-cm}`. -/
theorem exists_gradient_local (hS : Resolvent.Solves.Stmt) (hL : Gauge.Local.Stmt) :
    ∃ K c : ℝ, 0 < c ∧ ∀ (η : ℝ) (b b' : Drift) (y : Plane) (m : ℝ), 0 ≤ η → η ≤ 1 → 0 ≤ m →
      (∀ᵐ x ∂volume.restrict (Metric.ball y m), b x = b' x) →
      ‖∇ (mean η b) y - ∇ (mean η b') y‖ ≤ K * Real.exp (-(c * m)) := by
  obtain ⟨C₁, c₁, hc₁, hL⟩ := hL 1
  obtain ⟨C₂, c₂, hc₂, hS⟩ := hS 1
  refine ⟨|C₁| + |C₂| * 2, min c₁ c₂, by positivity, fun η b b' y m h0 h1 hm hbb => ?_⟩
  have h1' : η * 1 ≤ 1 := by linarith
  have mb (b : Drift) := (measurable_coord b.measurable_coe).aestronglyMeasurable (μ := volume)
  have l1 := ((hL η 1 b b' h0 one_pos h1' b.measurable_coe b.norm_value_le b'.measurable_coe
    b'.norm_value_le y m hm hbb).1 (fun x => b x 0) 1 (mb b)
      (.of_forall (abs_coord_le b.norm_value_le))).2
  have s (d : Drift) := hS η 1 b' h0 one_pos h1' b'.measurable_coe b'.norm_value_le
    (fun x => d x 0) y 1 (mb d) (.of_forall fun x => by
      have h2 : 1 ≤ Real.exp (c₂ * ‖x - y‖ / 1) := Real.one_le_exp (by positivity)
      linarith [abs_coord_le d.norm_value_le x])
  have s2 := hS η 1 b' h0 one_pos h1' b'.measurable_coe b'.norm_value_le
    (fun x => b x 0 - b' x 0) y (2 * Real.exp (-(c₂ * m))) ((mb b).sub (mb b')) (by
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet] at hbb
      filter_upwards [hbb] with x hx
      by_cases h2 : x ∈ Metric.ball y m
      · rw [hx h2, sub_self, abs_zero]
        positivity
      · rw [Metric.mem_ball, not_lt, dist_eq_norm] at h2
        have h3 : 1 ≤ Real.exp (-(c₂ * m)) * Real.exp (c₂ * ‖x - y‖ / 1) := by
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have : c₂ * m ≤ c₂ * ‖x - y‖ := by gcongr
          linarith
        have h4 := abs_sub (b x 0) (b' x 0)
        have h5 := abs_coord_le b.norm_value_le x
        have h6 := abs_coord_le b'.norm_value_le x
        rw [mul_assoc]
        linarith)
  have e1 : resolventMean η b' 1 (fun x => b x 0 - b' x 0) = fun x =>
      resolventMean η b' 1 (fun x => b x 0) x - resolventMean η b' 1 (fun x => b' x 0) x :=
    funext fun x => integral_sub ((s b).1 x) ((s b').1 x)
  have e2 : ∇ (resolventMean η b' 1 fun x => b x 0 - b' x 0) y =
      ∇ (resolventMean η b' 1 fun x => b x 0) y - ∇ (mean η b') y := by
    rw [e1]
    simp only [gradient, mean]
    rw [fderiv_fun_sub ((s b).2.1.differentiable (by simp) y)
      ((s b').2.1.differentiable (by simp) y), map_sub]
  have l2 := (s2.2.2.1 y).2
  rw [e2, sub_self, norm_zero, mul_zero, zero_div, Real.exp_zero, mul_one, div_one] at l2
  rw [div_one, mul_one, div_one] at l1
  have x1 : Real.exp (-(c₁ * m)) ≤ Real.exp (-(min c₁ c₂ * m)) := by
    gcongr; exact min_le_left _ _
  have x2 : Real.exp (-(c₂ * m)) ≤ Real.exp (-(min c₁ c₂ * m)) := by
    gcongr; exact min_le_right _ _
  have x3 : C₁ * Real.exp (-(c₁ * m)) ≤ |C₁| * Real.exp (-(min c₁ c₂ * m)) :=
    mul_le_mul (le_abs_self _) x1 (Real.exp_nonneg _) (abs_nonneg _)
  have x4 : C₂ * (2 * Real.exp (-(c₂ * m))) ≤ |C₂| * (2 * Real.exp (-(min c₁ c₂ * m))) :=
    mul_le_mul (le_abs_self _) (by gcongr) (by positivity) (abs_nonneg _)
  have l3 := norm_sub_le_norm_sub_add_norm_sub (∇ (mean η b) y)
    (∇ (resolventMean η b' 1 fun x => b x 0) y) (∇ (mean η b') y)
  have l1' : ‖∇ (mean η b) y - ∇ (resolventMean η b' 1 fun x => b x 0) y‖ ≤
    C₁ * Real.exp (-(c₁ * m)) := l1
  linarith

/-! ### The two local fields -/

/-- `b₀(y)` and `b(y)·∇(𝖯_1 b₀)(y)` are local fields, with constants independent of `η ≤ 1`. -/
theorem exists_localField (hS : Resolvent.Solves.Stmt) (hL : Gauge.Local.Stmt)
    (hC : Model.Continuous.Stmt) (hA : Resolvent.Affine.Stmt) :
    ∃ K c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      LocalField K c (fun b y => b y 0) ∧ LocalField K c fun b y => transport η b y := by
  obtain ⟨C, hC0, hM⟩ := exists_meanBounds hS
  obtain ⟨K₁, c, hc, hG⟩ := exists_gradient_local hS hL
  have hball (b : Drift) (y : Plane) (m : ℝ) : ∀ᵐ x ∂volume.restrict (Metric.ball y m),
      b x = Drift.cut (Metric.ball y m) b x := by
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [Drift.cut_ae_eq b (Metric.isOpen_ball (x := y) (ε := m)).measurableSet]
      with x hx hxU
    rw [hx, indicator_of_mem hxU]
  set K := 2 + 2 * C + |K₁| with hK
  have hK1 : 0 ≤ |K₁| := abs_nonneg _
  refine ⟨K, c, hc, fun η h0 h1 => ⟨⟨?_, fun b y => ?_, fun b y m hm => ?_, fun z b y => ?_⟩,
    ⟨?_, fun b y => ?_, fun b y m hm => ?_, fun z b y => transport_shift hA η z b y⟩⟩⟩
  · exact (by fun_prop : Continuous fun v : Plane => v 0).measurable.comp Drift.measurable_value
  · linarith [abs_coord_le b.norm_value_le y]
  · rcases hm.eq_or_lt with rfl | hm
    · rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
      have h2 := abs_coord_le b.norm_value_le y
      have h3 := abs_coord_le (Drift.cut (Metric.ball y 0) b).norm_value_le y
      linarith [abs_sub (b y 0) (Drift.cut (Metric.ball y 0) b y 0)]
    · rw [value_cut b y hm, sub_self, abs_zero]
      positivity
  · rw [shift_apply]
  · have h2 := (hC η 1 h0 one_pos).2.2.2.2 (fun b x => b x 0) 1
      (fun b => ⟨(measurable_coord b.measurable_coe).aestronglyMeasurable,
        .of_forall (abs_coord_le b.norm_value_le)⟩)
      (fun bs b h => h.mono fun x hx =>
        ((by fun_prop : Continuous fun v : Plane => v 0).tendsto _).comp hx)
    exact (continuous_inner (𝕜 := ℝ) (E := Plane)).measurable.comp
      (Drift.measurable_value.prodMk h2.2.measurable)
  · linarith [abs_transport_le hM h0 h1 b.measurable_coe b.norm_value_le y]
  · set b' := Drift.cut (Metric.ball y m) b
    rcases hm.eq_or_lt with rfl | hm'
    · rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
      have h2 := abs_transport_le hM h0 h1 b.measurable_coe b.norm_value_le y
      have h3 := abs_transport_le hM h0 h1 b'.measurable_coe b'.norm_value_le y
      linarith [abs_sub (transport η b y) (transport η b' y)]
    · have e : transport η b y - transport η b' y =
          ⟪b y, ∇ (mean η b) y - ∇ (mean η b') y⟫ := by
        rw [inner_sub_right, transport, transport, value_cut b y hm']
      rw [e]
      calc _ ≤ ‖b y‖ * ‖∇ (mean η b) y - ∇ (mean η b') y‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (K₁ * Real.exp (-(c * m))) := mul_le_mul (b.norm_value_le y)
            (hG η b b' y m h0 h1 hm (hball b y m)) (norm_nonneg _) zero_le_one
        _ ≤ K * Real.exp (-(c * m)) := by
            rw [one_mul]
            gcongr
            linarith [le_abs_self K₁]

end PlanarDrift.FlowOne
