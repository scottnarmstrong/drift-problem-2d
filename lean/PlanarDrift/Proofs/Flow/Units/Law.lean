module

public import PlanarDrift.Proofs.Flow.Units.Dilate
public import PlanarDrift.Statements.Model.Continuity

/-! The law of `X_{T_r}` in other units and for shifted drifts, and its second moment about the
starting point, for `Flow.Units` and `Flow.Observables` (§7.1, §7.4). -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowUnits

variable {η r : ℝ}

theorem ac_law (η : ℝ) (b : Plane → Plane) (r : ℝ) (x : Plane) : resolventLaw η b r x ≪ volume :=
  (withDensity_absolutelyContinuous _ _).smul_left _

/-- The field `b(s ·)` in the form of the statements on similarities. -/
theorem similar_eq (b : Plane → Plane) (s : ℝ) :
    (fun y => (LinearIsometryEquiv.refl ℝ Plane).symm
      (b (0 + s • LinearIsometryEquiv.refl ℝ Plane y))) = fun y => b (s • y) := by
  funext y
  rw [zero_add]
  rfl

/-- `Resolvent.Affine` for the drift `b(s ·)`. -/
theorem law_dilate (hA : Resolvent.Affine.Stmt) (η : ℝ) (b : Drift) {K s : ℝ} (hK : 0 < K)
    (hs : 0 < s) (y : Plane) : resolventLaw η b (K * s) (s • y) =
      (resolventLaw (s * η) (Drift.dilate s b) K y).map fun x => s • x := by
  have h := (hA η (K * s) s b _ (LinearIsometryEquiv.refl ℝ Plane) 0 (by positivity) hs
    b.measurable_coe b.norm_value_le rfl).2 y
  rw [similar_eq, resolventLaw_congr (Drift.dilate_ae_eq b s).symm,
    mul_div_cancel_right₀ _ hs.ne'] at h
  simpa using h

/-- `Resolvent.Affine` for a shifted drift. -/
theorem law_shift (hA : Resolvent.Affine.Stmt) (η : ℝ) (b : Drift) (hr : 0 < r) (z x : Plane) :
    resolventLaw η b r (x + z) =
      (resolventLaw η (Drift.shift z b) r x).map fun y => y + z := by
  have h := (hA η r 1 b _ (LinearIsometryEquiv.refl ℝ Plane) z hr one_pos
    b.measurable_coe b.norm_value_le rfl).2 x
  have h1 : (fun y => (LinearIsometryEquiv.refl ℝ Plane).symm
      (b (z + (1 : ℝ) • LinearIsometryEquiv.refl ℝ Plane y))) = Drift.shift z b := by
    funext y
    rw [shift_apply, add_comm y, one_smul]
    rfl
  rw [h1] at h
  simpa [add_comm z] using h

/-- `𝐄ˣ|X_{T_r} - x|²`, in `[0,∞]`. -/
@[expose] noncomputable def secondMom (η : ℝ) (b : Plane → Plane) (r : ℝ) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x)

theorem secondMom_dilate (hA : Resolvent.Affine.Stmt) (η : ℝ) (b : Drift) {K s : ℝ} (hK : 0 < K)
    (hs : 0 < s) (y : Plane) : secondMom η b (K * s) (s • y) =
      ENNReal.ofReal (s ^ 2) * secondMom (s * η) (Drift.dilate s b) K y := by
  rw [secondMom, law_dilate hA η b hK hs, lintegral_map (by fun_prop) (measurable_const_smul s),
    secondMom, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [← smul_sub, enorm_smul, mul_pow, Real.enorm_of_nonneg hs.le, ENNReal.ofReal_pow hs.le]

theorem secondMom_shift (hA : Resolvent.Affine.Stmt) (η : ℝ) (b : Drift) (hr : 0 < r)
    (z x : Plane) : secondMom η (Drift.shift z b) r x = secondMom η b r (x + z) := by
  rw [secondMom, secondMom, law_shift hA η b hr, lintegral_map (by fun_prop)
    (measurable_add_const z)]
  simp only [add_sub_add_right_eq_sub]

theorem measurable_secondMom (hM : Model.Measurable.Stmt.{0}) (hr : 0 < r) :
    Measurable fun q : Drift × Plane => secondMom η q.1 r q.2 := by
  have h0 := (hM Drift (fun b => b) η (r ^ 2)⁻¹ Drift.measurable_value
    fun b x => b.norm_value_le x).1 (by positivity)
  have h1 (q : Drift × Plane) : secondMom η q.1 r q.2 = ENNReal.ofReal (r ^ 2)⁻¹ *
      ∫⁻ y, greenDensity η q.1 (r ^ 2)⁻¹ q.2 y * ‖y - q.2‖ₑ ^ 2 := by
    have h2 : Measurable fun y : Plane => (q.1, q.2, y) := by fun_prop
    have h3 := h0.comp h2
    simp only [Function.comp_def] at h3
    rw [secondMom, resolventLaw, lintegral_smul_measure, green,
      lintegral_withDensity_eq_lintegral_mul _ h3 (by fun_prop)]
    rfl
  simp only [h1]
  refine Measurable.const_mul ?_ _
  have h4 : Measurable fun p : (Drift × Plane) × Plane => (p.1.1, p.1.2, p.2) := by fun_prop
  have h5 := h0.comp h4
  simp only [Function.comp_def] at h5
  have h6 : Measurable fun p : (Drift × Plane) × Plane => ‖p.2 - p.1.2‖ₑ ^ 2 := by fun_prop
  exact (h5.mul h6).lintegral_prod_right'

/-- The mean second moment is periodic. -/
theorem lintegral_secondMom_periodic (hA : Resolvent.Affine.Stmt) {μ : Measure Drift} {Q : ℝ}
    (hμ : IsDriftLaw μ Q) (hr : 0 < r) (k : Fin 2 → ℤ) (x : Plane) :
    ∫⁻ b : Drift, secondMom η b r (x + latticePoint k) ∂μ =
      ∫⁻ b : Drift, secondMom η b r x ∂μ := by
  rw [← lintegral_shift hμ k fun b => secondMom η b r x]
  exact lintegral_congr fun b => (secondMom_shift hA η b hr _ x).symm

theorem lintegral_secondMom_swap (hM : Model.Measurable.Stmt.{0}) (hr : 0 < r) (μ : Measure Drift)
    [SFinite μ] (ν : Measure Plane) [SFinite ν] :
    ∫⁻ b : Drift, (∫⁻ x, secondMom η b r x ∂ν) ∂μ = ∫⁻ x, (∫⁻ b : Drift, secondMom η b r x ∂μ) ∂ν :=
  lintegral_lintegral_swap (measurable_secondMom hM hr).aemeasurable

/-- The integral of `runningDiffusivity` over the open unit square with centre `0`. -/
theorem lintegral_secondMom_openSquare (hA : Resolvent.Affine.Stmt) (hM : Model.Measurable.Stmt.{0})
    {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ} (hμ : IsDriftLaw μ Q) (hr : 0 < r) :
    ∫⁻ b : Drift, (∫⁻ x in openSquare 0 1, secondMom η b r x) ∂μ =
      ∫⁻ b : Drift, (∫⁻ x in unitCell, secondMom η b r x) ∂μ := by
  rw [lintegral_secondMom_swap hM hr, lintegral_secondMom_swap hM hr]
  exact setLIntegral_openSquare (lintegral_secondMom_periodic hA hμ hr)

/-- `𝖯_r b`, in units of `s`. -/
theorem mean_dilate (hA : Resolvent.Affine.Stmt) (η : ℝ) (b : Drift) {K s : ℝ} (hK : 0 < K)
    (hs : 0 < s) (y : Plane) :
    resolventMean (s * η) (Drift.dilate s b) K (Drift.dilate s b) y =
      resolventMean η b (K * s) b (s • y) := by
  rw [resolventMean, resolventMean, law_dilate hA η b hK hs]
  refine Eq.trans ?_ ((Homeomorph.smulOfNeZero s hs.ne').measurableEmbedding.integral_map
    (μ := resolventLaw (s * η) (Drift.dilate s b) K y) b).symm
  exact integral_congr_ae ((ac_law _ _ _ _).ae_le (Drift.dilate_ae_eq b s))

end PlanarDrift.FlowUnits
