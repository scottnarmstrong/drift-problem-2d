module

public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Statements.Bg.ProbIndep
public import PlanarDrift.Statements.Model.Drift

/-! Independence for families of sets, from (P2) for two sets, and the decay of covariances of
quantities which depend little on the drift far away (`u.model.indep`, `u.model.cov.decay`;
§1.1, §5.2). -/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace PlanarDrift

/-- `u.model.indep`, from `Bg.SeparatedIndep`. -/
theorem Drift.Independent.proof_of (h : Bg.SeparatedIndep.Stmt) : Drift.Independent.Stmt := by
  intro μ _ Q hμ ι V hV hd
  obtain ⟨h1, h2⟩ := h Drift ι μ (fun U => Drift.sigma U)
    (fun U U' hU => Drift.sigma_mono U.isOpen.measurableSet U'.isOpen.measurableSet hU)
    (fun U U' hU => hμ.independent U U' U.isOpen U'.isOpen hU) (fun i => ⟨V i, hV i⟩) hd
  exact ⟨h1, fun X _ F hF hc => h2 X F fun i => Drift.measurable_sigma (hF i) (hc i)⟩

private theorem abs_cov_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {A B : ℝ} (hX : Measurable X) (hY : Measurable Y) (hA : ∀ ω, |X ω| ≤ A)
    (hB : ∀ ω, |Y ω| ≤ B) : |cov[X, Y; μ]| ≤ 2 * A * B := by
  have hA0 : 0 ≤ A := by
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hA ω)
  have h1 : MemLp X 2 μ := MemLp.of_bound hX.aestronglyMeasurable A (.of_forall hA)
  have h2 : MemLp Y 2 μ := MemLp.of_bound hY.aestronglyMeasurable B (.of_forall hB)
  have key (Z : Ω → ℝ) (C : ℝ) (hC : ∀ ω, |Z ω| ≤ C) : |∫ ω, Z ω ∂μ| ≤ C := by
    have h : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ C := .of_forall fun ω => (Real.norm_eq_abs _).trans_le (hC ω)
    simpa using norm_integral_le_of_norm_le_const h
  rw [covariance_eq_sub h1 h2]
  refine (abs_sub _ _).trans ?_
  have h3 : |∫ ω, (X * Y) ω ∂μ| ≤ A * B := key _ _ fun ω => by
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hA ω) (hB ω) (abs_nonneg _) hA0
  have h4 : |(∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul (key X A hA) (key Y B hB) (abs_nonneg _) hA0
  linarith

/-- `u.model.cov.decay`, the probabilistic part. -/
theorem Drift.CovDecay.proof : Drift.CovDecay.Stmt := by
  intro μ _ Q hμ X Y x x' M a c ha hc hX hY hM hloc
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0).1
  have hXY := abs_cov_le (μ := μ) hX hY (fun b => (hM b).1) fun b => (hM b).2
  rcases lt_or_ge (dist x x') 1 with hd | hd
  · have h1 : 1 ≤ Real.exp (-(c * (dist x x' - 1) / 2)) := Real.one_le_exp (by nlinarith)
    have h2 : 0 ≤ 4 * M * (M + a) := by positivity
    calc |cov[X, Y; μ]| ≤ 2 * M * M := hXY
      _ ≤ 4 * M * (M + a) * 1 := by nlinarith [mul_nonneg hM0 ha, mul_nonneg hM0 hM0]
      _ ≤ _ := by gcongr
  · set m := (dist x x' - 1) / 2 with hm
    have hm0 : 0 ≤ m := by rw [hm]; linarith
    set U := Metric.ball x m
    set V := Metric.ball x' m
    have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
    have hV : MeasurableSet V := Metric.isOpen_ball.measurableSet
    set X' := fun b => X (Drift.cut U b)
    set Y' := fun b => Y (Drift.cut V b)
    have hX' : Measurable X' := hX.comp (Drift.continuous_cut hU).measurable
    have hY' : Measurable Y' := hY.comp (Drift.continuous_cut hV).measurable
    have hX1 : Measurable[Drift.sigma U] X' := hX.comp (comap_measurable _)
    have hY1 : Measurable[Drift.sigma V] Y' := hY.comp (comap_measurable _)
    have hind : IndepFun X' Y' μ := by
      refine indep_of_indep_of_le_left (indep_of_indep_of_le_right
        (hμ.independent U V Metric.isOpen_ball Metric.isOpen_ball fun y hy z hz => ?_)
        hY1.comap_le) hX1.comap_le
      have h1 := Metric.mem_ball.1 hy
      have h2 := Metric.mem_ball.1 hz
      have h3 := dist_triangle4 x y z x'
      rw [dist_comm x y] at h3
      have h4 : dist x x' = 1 + 2 * m := by rw [hm]; ring
      linarith
    have mem (Z : Drift → ℝ) (hZ : Measurable Z) (C : ℝ) (hC : ∀ b, |Z b| ≤ C) : MemLp Z 2 μ :=
      MemLp.of_bound hZ.aestronglyMeasurable C (.of_forall hC)
    have mX := mem X hX M fun b => (hM b).1
    have mY := mem Y hY M fun b => (hM b).2
    have mX' := mem X' hX' M fun b => (hM _).1
    have mY' := mem Y' hY' M fun b => (hM _).2
    have h0 : cov[X', Y'; μ] = 0 := hind.covariance_eq_zero mX' mY'
    have h1 : cov[X, Y; μ] = cov[X - X', Y; μ] + cov[X', Y - Y'; μ] := by
      rw [covariance_sub_left mX mX' mY, covariance_sub_right mX' mY mY', h0]
      ring
    have h2 : |cov[X - X', Y; μ]| ≤ 2 * (a * Real.exp (-(c * m))) * M :=
      abs_cov_le (hX.sub hX') hY (fun b => (hloc m hm0 b).1) fun b => (hM b).2
    have h3 : |cov[X', Y - Y'; μ]| ≤ 2 * M * (a * Real.exp (-(c * m))) :=
      abs_cov_le hX' (hY.sub hY') (fun b => (hM _).1) fun b => (hloc m hm0 b).2
    have h4 : c * (dist x x' - 1) / 2 = c * m := by rw [hm]; ring
    rw [h1, h4]
    refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
    have h5 : 0 ≤ M * M * Real.exp (-(c * m)) := by positivity
    nlinarith

end PlanarDrift
