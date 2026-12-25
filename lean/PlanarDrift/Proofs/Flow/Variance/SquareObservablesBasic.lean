module

public import PlanarDrift.Proofs.Flow.Units.Moments
public import PlanarDrift.Proofs.Model.Resolvent.Born
public import PlanarDrift.Proofs.Model.Resolvent.Kernel
public import PlanarDrift.Proofs.Model.Continuity.Measurable
public import PlanarDrift.Defs.FlowVariance

/-! Common facts for the targets `Flow.SquareObservables` and `Flow.VarianceSplit` (Proposition
7.14,
§7.10): the quenched mean is measurable in the drift and the starting point, also for `η = 0`,
its components are the means of the components, and the square of the mean displacement is at most
the second moment. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.SquareObservables

variable {η r : ℝ}

/-- The resolvent is measurable in the drift and the starting point, for every `η`. -/
theorem measurable_law (η : ℝ) (hr : 0 < r) :
    Measurable fun q : Drift × Plane => resolventLaw η q.1 r q.2 := by
  have h0 := (Model.Measurable.proof_of Resolvent.Born.proof Drift (fun b => b) η (r ^ 2)⁻¹
    Drift.measurable_value fun b x => b.norm_value_le x).1 (by positivity)
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h1 : (fun q : Drift × Plane => resolventLaw η q.1 r q.2 s) =
      fun q => ENNReal.ofReal (r ^ 2)⁻¹ * ∫⁻ y in s, greenDensity η q.1 (r ^ 2)⁻¹ q.2 y := by
    funext q
    rw [resolventLaw, Measure.smul_apply, green, withDensity_apply _ hs, smul_eq_mul]
  rw [h1]
  refine Measurable.const_mul ?_ _
  have h2 : Measurable fun p : (Drift × Plane) × Plane => (p.1.1, p.1.2, p.2) := by fun_prop
  have h3 := h0.comp h2
  simp only [Function.comp_def] at h3
  exact h3.lintegral_prod_right' (ν := volume.restrict s)

/-- The resolvent as a kernel on drifts and starting points. -/
@[expose] noncomputable def lawKernel (η : ℝ) (hr : 0 < r) : Kernel (Drift × Plane) Plane :=
  ⟨fun q => resolventLaw η q.1 r q.2, measurable_law η hr⟩

theorem isMarkov_lawKernel (hη : 0 ≤ η) (hr : 0 < r) : IsMarkovKernel (lawKernel η hr) :=
  ⟨fun q => FlowUnits.isProb_law Resolvent.Law.proof hη hr q.1 q.2⟩

/-- The quenched mean is measurable in the drift and the starting point. -/
theorem measurable_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hη : 0 ≤ η) (hr : 0 < r) {f : Plane → E} (hf : Measurable f) :
    Measurable fun q : Drift × Plane => resolventMean η q.1 r f q.2 := by
  have := isMarkov_lawKernel hη hr
  have h1 : StronglyMeasurable (Function.uncurry fun (_ : Drift × Plane) (y : Plane) => f y) :=
    (hf.comp measurable_snd).stronglyMeasurable
  have h2 : StronglyMeasurable fun q : Drift × Plane => ∫ y, f y ∂(lawKernel η hr q) :=
    h1.integral_kernel_prod_right
  exact h2.measurable

/-- The components of the mean are the means of the components. -/
theorem mean_apply (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (x : Plane) (i : Fin 2) :
    resolventMean η b r (fun y => y) x i = resolventMean η b r (fun y => y i) x := by
  have := FlowUnits.isProb_law Resolvent.Law.proof hη hr b x
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    ((FlowUnits.memLp_id Resolvent.Law.proof hη hr b x).integrable one_le_two)).symm

/-- The squared mean displacement is at most the second moment. -/
theorem square_le (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (x : Plane) :
    ‖resolventMean η b r (fun y => y) x - x‖ₑ ^ 2 ≤ FlowUnits.secondMom η b r x := by
  have := FlowUnits.isProb_law Resolvent.Law.proof hη hr b x
  have hi := (FlowUnits.memLp_id Resolvent.Law.proof hη hr b x).integrable one_le_two
  have e : resolventMean η b r (fun y => y) x - x = ∫ y, (y - x) ∂(resolventLaw η b r x) := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
      resolventMean]
  rw [e]
  have h1 : ‖∫ y, (y - x) ∂(resolventLaw η b r x)‖ₑ ≤
      eLpNorm (fun y => y - x) 2 (resolventLaw η b r x) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm (by fun_prop)]
    exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  refine (pow_le_pow_left₀ zero_le h1 2).trans_eq ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (by fun_prop),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp [FlowUnits.secondMom]

/-- A bounded function has a finite integral over the unit cell and a probability measure. -/
theorem lintegral_cell_ne_top {μ : Measure Drift} [IsProbabilityMeasure μ]
    {F : Drift → Plane → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ∞) (h : ∀ b x, F b x ≤ B) :
    ∫⁻ b, (∫⁻ x in unitCell, F b x) ∂μ ≠ ∞ := by
  have hv : volume unitCell ≠ ∞ := by simp [BgMean.volume_unitCell]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hB hv)
    ((lintegral_mono fun b => (lintegral_mono fun x => h b x).trans_eq
      (setLIntegral_const _ _)).trans ?_)
  rw [lintegral_const, measure_univ, mul_one]

end PlanarDrift.SquareObservables
