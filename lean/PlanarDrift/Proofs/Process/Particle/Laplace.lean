module

public import PlanarDrift.Defs.Particle
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import MarkovProcess.Analysis.ExpPrimitive

/-! Averages over an exponential time (§1.4): the integral with respect to `expMeasure`, the
integral of a primitive, and the integral with respect to a mixture of measures. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarDrift.Particle

/-- The integral of a real function with respect to the exponential law of rate `μ`. -/
theorem integral_expMeasure {μ : ℝ} (hμ : 0 < μ) (g : ℝ → ℝ) :
    ∫ t, g t ∂(expMeasure μ) = μ * ∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) * g t := by
  have hm : Measurable (exponentialPDF μ) := (measurable_exponentialPDFReal μ).ennreal_ofReal
  have h1 : ∫ t, g t ∂(expMeasure μ) = ∫ t, (exponentialPDF μ t).toReal • g t :=
    integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun t => ENNReal.ofReal_lt_top) g
  rw [h1, setIntegral_congr_set Ioi_ae_eq_Ici, ← integral_indicator measurableSet_Ici,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases ht : 0 ≤ t
  · simp only [exponentialPDF_of_nonneg ht, indicator_of_mem (mem_Ici.2 ht), smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity), neg_mul, mul_assoc]
  · simp only [exponentialPDF_of_neg (not_le.1 ht), ENNReal.toReal_zero, zero_smul,
      indicator_of_notMem (fun h => ht (mem_Ici.1 h)), mul_zero]

theorem integrableOn_exp_mul {μ : ℝ} (hμ : 0 < μ) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ t, |h t| ≤ C) : IntegrableOn (fun t => Real.exp (-μ * t) * h t) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hμ) 0).mul_bdd (c := C)
    hh.aestronglyMeasurable (.of_forall hC)

/-- The Laplace transform of a primitive. -/
theorem laplace_primitive {μ : ℝ} (hμ : 0 < μ) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ t, |h t| ≤ C) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, h s =
      μ⁻¹ * ∫ s in Ioi (0 : ℝ), Real.exp (-μ * s) * h s := by
  let H : ℝ × ℝ → ℝ := fun p => (Real.exp (-μ * p.1) * h p.1) * Real.exp (-μ * p.2)
  have hH : Measurable H := by fun_prop
  have hi : Integrable ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator H) (volume.prod volume) := by
    rw [integrable_indicator_iff (measurableSet_Ioi.prod measurableSet_Ioi), IntegrableOn,
      ← Measure.prod_restrict]
    exact (integrableOn_exp_mul hμ hh hC).mul_prod (integrableOn_exp_mul_Ioi (neg_neg_of_pos hμ) 0)
  have h1 := intervalIntegral.integral_timeTriangle_sub hH hi
  have h2 : ∀ s : ℝ, ∫ u in Ioi (0 : ℝ), H (s, u) = μ⁻¹ * (Real.exp (-μ * s) * h s) := by
    intro s
    simp only [H]
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hμ) 0]
    simp [mul_comm]
  simp only [h2] at h1
  rw [integral_const_mul] at h1
  rw [← h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [H]
  rw [intervalIntegral.integral_of_le (le_of_lt ht), integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only
  have : Real.exp (-μ * t) = Real.exp (-μ * s) * Real.exp (-μ * (t - s)) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]; ring

theorem integral_exp_neg {μ : ℝ} (hμ : 0 < μ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) = μ⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hμ) 0]
  simp

/-- The integral of a bounded function with respect to a mixture of measures. -/
theorem integral_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α}
    [SFinite m] {κ : Kernel α β} [IsSFiniteKernel κ] {f : β → ℝ} (hf : Integrable f (m.bind κ)) :
    ∫ y, f y ∂(m.bind κ) = ∫ a, ∫ y, f y ∂(κ a) ∂m := by
  have h1 : Integrable (fun p : α × β => f p.2) (m ⊗ₘ κ) :=
    (Measure.integrable_compProd_snd_iff hf.1).2 hf
  have h2 := Measure.integral_compProd h1
  rw [← h2, ← Measure.snd_compProd, Measure.snd]
  refine integral_map measurable_snd.aemeasurable ?_
  rw [← Measure.snd, Measure.snd_compProd]
  exact hf.1

end PlanarDrift.Particle
