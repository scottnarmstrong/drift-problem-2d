module

public import PlanarDrift.Defs.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-! The norm of `L²` as an integral, and the inequality of Cauchy and Schwarz for functions. -/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-- The norm of `L²` is the root of the integral of the square. -/
theorem eLpNorm_two_eq_ofReal_sqrt {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal √(∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp

/-- Cauchy–Schwarz. -/
theorem Basic.abs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, ‖f x‖ ^ 2 ∂μ) * √(∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have h := abs_real_inner_le_norm (hg.toLp g) (hf.toLp f)
  rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_two_eq_ofReal_sqrt hf, eLpNorm_two_eq_ofReal_sqrt hg,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    L2.inner_def, mul_comm] at h
  refine le_of_eq_of_le (congrArg _ (integral_congr_ae ?_)) h
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  simp [h1, h2]

/-- The inequality of Cauchy and Schwarz with bounds of the norms. -/
theorem Basic.abs_integral_mul_le_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (h1 : eLpNorm f 2 μ ≤ ENNReal.ofReal A) (h2 : eLpNorm g 2 μ ≤ ENNReal.ofReal B) :
    |∫ x, f x * g x ∂μ| ≤ A * B := by
  have h3 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1)
    (fun a b : ℝ => a * b) 1 continuous_mul hf hg (.of_forall fun x => by simp)
  have h4 : ‖∫ x, f x * g x ∂μ‖ₑ ≤ ENNReal.ofReal (A * B) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm (f := fun x => f x * g x) (hf.mul hg),
      ENNReal.ofReal_mul' hB]
    refine h3.trans ?_
    rw [ENNReal.coe_one, one_mul]
    gcongr
  rw [← ofReal_norm] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4

end PlanarDrift
