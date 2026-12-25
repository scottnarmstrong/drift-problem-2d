module

public import MarkovProcess.Feller.Resolvent
public import MarkovProcess.Kernel.ConservativeResolvent
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
public import Mathlib.Probability.Distributions.Exponential

/-! Kernels which are the Laplace transform of a Feller semigroup: an equality of integrals of
functions in `C₀` becomes an equality of measures with the exponential law, and the semigroup loses
no mass if the kernels do not. Used for `Bg.C0Resolvent.Stmt`. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology MarkovProcess
open scoped ENNReal NNReal ZeroAtInfty CompactlySupported

namespace PlanarDrift.Semigroup

/-- The integral with respect to the exponential law of rate `μ`. -/
theorem lintegral_expMeasure (μ : ℝ) (hμ : 0 < μ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂(expMeasure μ) =
      ENNReal.ofReal μ * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-μ * t)) * g t := by
  have hm : Measurable (exponentialPDF μ) :=
    (measurable_exponentialPDFReal μ).ennreal_ofReal
  have h1 : ∫⁻ t, g t ∂(expMeasure μ) = ∫⁻ t, exponentialPDF μ t * g t :=
    lintegral_withDensity_eq_lintegral_mul _ hm hg
  have hm2 : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-μ * t)) * g t := by fun_prop
  rw [h1, Measure.restrict_congr_set Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici,
    ← lintegral_const_mul _ (hm2.indicator measurableSet_Ici)]
  refine lintegral_congr fun t => ?_
  by_cases ht : 0 ≤ t
  · rw [exponentialPDF_of_nonneg ht, indicator_of_mem (mem_Ici.2 ht), ENNReal.ofReal_mul hμ.le,
      neg_mul, mul_assoc]
  · rw [exponentialPDF_of_neg (not_le.1 ht), indicator_of_notMem (fun h => ht (mem_Ici.1 h)),
      zero_mul, mul_zero]

variable {X : Type*} [MeasurableSpace X]

private theorem measurable_time (P : SubMarkovKernelSemigroup X) (x : X) :
    Measurable fun t : ℝ => P t.toNNReal x :=
  P.measurable_kernel.comp (measurable_real_toNNReal.prodMk measurable_const)

/-- The integral with respect to the law at an exponential time. -/
private theorem lintegral_bind_expMeasure (P : SubMarkovKernelSemigroup X) {μ : ℝ} (hμ : 0 < μ)
    (x : X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂((expMeasure μ).bind fun t => P t.toNNReal x) =
      ENNReal.ofReal μ * P.kernelResolvent μ f x := by
  have hm := measurable_time P x
  rw [Measure.lintegral_bind hm.aemeasurable hf.aemeasurable,
    lintegral_expMeasure μ hμ (g := fun t => ∫⁻ y, f y ∂(P t.toNNReal x))
      ((Measure.measurable_lintegral hf).comp hm)]
  rfl

/-- If the law at one exponential time has mass one, no mass is lost. -/
theorem isConservative_of_expMeasure (P : SubMarkovKernelSemigroup X) {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ x, ((expMeasure μ).bind fun t => P t.toNNReal x) univ = 1) : P.IsConservative := by
  refine P.isConservative_of_kernelResolvent_one hμ fun x => ?_
  rw [← lintegral_bind_expMeasure P hμ x measurable_const, lintegral_one, h x]

variable [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]

/-- Laplace transform on `C₀` gives the Laplace transform of the measures. -/
theorem eq_bind_expMeasure (P : SubMarkovKernelSemigroup X) (hP : P.IsFellerKernelSemigroup)
    (μ : Semigroup.PositiveShift) (x : X) (ν : Measure X) [IsProbabilityMeasure ν]
    (h : ∀ f : C₀(X, ℝ), hP.c0Semigroup.resolvent μ f x = (μ : ℝ)⁻¹ * ∫ y, f y ∂ν) :
    ν = (expMeasure (μ : ℝ)).bind fun t => P t.toNNReal x := by
  have hμ : (0 : ℝ) < μ := μ.2
  have := isProbabilityMeasure_expMeasure hμ
  have hm := measurable_time P x
  have hfin : IsFiniteMeasure ((expMeasure (μ : ℝ)).bind fun t => P t.toNNReal x) := by
    refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
    rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
    exact (lintegral_mono fun t : ℝ => P.measure_univ_le_one t.toNNReal x).trans (by simp)
  refine Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun f => ?_
  let g : C₀(X, ℝ) := PositiveC0OperatorMeasure.compactlySupportedToC0LinearMap f.toReal
  have hg : ∀ y, g y = (f y : ℝ) := fun y =>
    (PositiveC0OperatorMeasure.compactlySupportedToC0LinearMap_apply f.toReal y).trans
      (CompactlySupportedContinuousMap.toReal_apply f y)
  have hg0 : ∀ y, 0 ≤ g y := fun y => by rw [hg]; exact (f y).coe_nonneg
  have hgi : Integrable (fun y => g y) ν := g.toBCF.integrable ν
  have h1 : ∫⁻ y, ENNReal.ofReal (g y) ∂((expMeasure (μ : ℝ)).bind fun t => P t.toNNReal x) =
      ∫⁻ y, ENNReal.ofReal (g y) ∂ν := by
    rw [lintegral_bind_expMeasure P hμ x (by fun_prop),
      hP.kernelResolvent_ofReal_eq_resolvent μ g hg0 x, h g, ← ENNReal.ofReal_mul hμ.le,
      mul_inv_cancel_left₀ hμ.ne', ofReal_integral_eq_lintegral_ofReal hgi
        (Eventually.of_forall hg0)]
  simp only [← hg]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0)
      g.continuous.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0)
      g.continuous.aestronglyMeasurable, h1]

end PlanarDrift.Semigroup
