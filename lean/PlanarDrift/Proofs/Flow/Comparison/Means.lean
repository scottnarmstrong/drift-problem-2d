module

public import PlanarDrift.Proofs.Bg.Triadic.Coords
public import PlanarDrift.Proofs.Flow.Comparison.Far
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Integrals over the cell `□_0`, for the assembly of Proposition 7.13, §7.7: they are
continuous functionals of the data, and they are bounded by mean squares. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.FlowComparison

open Norms

theorem isProbability_cell (z : Plane) :
    IsProbabilityMeasure (volume.restrict (openSquare z 1)) := by
  have := isProbabilityMeasure_squareMeasure (z := z) one_pos
  rwa [squareMeasure_one] at this

theorem square_one_subset {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : openSquare 0 1 ⊆ openSquare 0 (ℓ : ℝ) :=
  Hoelder.openSquare_mono 0 (by exact_mod_cast hℓ)

theorem memLp_fn {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w : LocalSpace ℓ) :
    MemLp w.fn 2 (volume.restrict (openSquare 0 1)) := by
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h1 := (memLp_squareMeasure_iff hℓ0).1 (Lp.memLp (LocalSpace.toLp (ℓ : ℝ) w))
  refine (h1.mono_measure (Measure.restrict_mono (square_one_subset hℓ) le_rfl)).ae_eq ?_
  refine ae_restrict_of_forall_mem (isOpen_openSquare 0 1).measurableSet fun x hx => ?_
  rw [LocalSpace.fn, indicator_of_mem (square_one_subset hℓ hx)]

/-- The integral over the cell against a bounded function is a continuous functional. -/
theorem exists_functional {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {f : Plane → ℝ} (hf : Measurable f)
    (hf1 : ∀ x ∈ openSquare 0 1, |f x| ≤ 1) :
    ∃ I : LocalSpace ℓ →L[ℝ] ℝ, (∀ w, I w = ∫ x in openSquare 0 1, f x * w.fn x) ∧
      ∀ w, |I w| ≤ (ℓ : ℝ) ^ 2 * ‖w‖ := by
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hS := (isOpen_openSquare 0 1).measurableSet
  have hT := (isOpen_openSquare 0 (ℓ : ℝ)).measurableSet
  have := isProbabilityMeasure_squareMeasure (z := 0) hℓ0
  set φ : Plane → ℝ := (openSquare 0 1).indicator f with hφ
  have hb : ∀ x, ‖φ x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ openSquare 0 1
    · rw [hφ, indicator_of_mem hx]; exact hf1 x hx
    · rw [hφ, indicator_of_notMem hx]; simp
  have hφm : MemLp φ 2 (squareMeasure 0 (ℓ : ℝ)) :=
    MemLp.of_bound (hf.indicator hS).aestronglyMeasurable 1 (.of_forall hb)
  set v := hφm.toLp φ
  have hv : ‖v‖ ≤ 1 := by
    refine (Lp.norm_le_of_ae_bound zero_le_one ?_).trans (le_of_eq ?_)
    · filter_upwards [hφm.coeFn_toLp] with x hx
      rw [hx]; exact hb x
    · simp [measureUnivNNReal, measure_univ]
  refine ⟨((ℓ : ℝ) ^ 2) • (innerSL ℝ v).comp (LocalSpace.toLp (ℓ : ℝ)), fun w => ?_, fun w => ?_⟩
  · have e1 : ⟪v, LocalSpace.toLp (ℓ : ℝ) w⟫ =
        ∫ x, φ x * LocalSpace.toLp (ℓ : ℝ) w x ∂squareMeasure 0 (ℓ : ℝ) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφm.coeFn_toLp] with x hx
      rw [hx]; simp [mul_comm]
    have e2 : ∫ x, φ x * LocalSpace.toLp (ℓ : ℝ) w x ∂squareMeasure 0 (ℓ : ℝ) =
        ((ℓ : ℝ) ^ 2)⁻¹ * ∫ x in openSquare 0 1, f x * w.fn x := by
      rw [← setAverage_eq_integral, setAverage_eq, Hoelder.volume_real_openSquare 0 hℓ0.le,
        smul_eq_mul]
      congr 1
      rw [← integral_indicator hT, ← integral_indicator hS]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ openSquare 0 1
      · simp [hφ, LocalSpace.fn, hx, square_one_subset hℓ hx]
      · simp [hφ, hx]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul]
    rw [e1, e2, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  · simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    gcongr
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hv (LocalSpace.norm_toLp_le w)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {F : Drift → Plane → ℝ} {ε : ℝ}

/-- The square of an integral over the cell. -/
theorem enorm_integral_sq_le (f : Plane → ℝ) :
    ‖∫ x in openSquare 0 1, f x‖ₑ ^ 2 ≤ ∫⁻ x in openSquare 0 1, ‖f x‖ₑ ^ 2 := by
  have := isProbability_cell 0
  by_cases hf : AEStronglyMeasurable f (volume.restrict (openSquare 0 1))
  · rw [← Spaces.eLpNorm_two_sq hf]
    gcongr
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hf]
    exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  · rw [integral_non_aestronglyMeasurable hf]; simp

theorem lintegral_abs_le (hε : 0 < ε)
    (h : ∫⁻ b, (∫⁻ x in openSquare 0 1, ‖F b x‖ₑ ^ 2) ∂μ ≤ ENNReal.ofReal (ε ^ 2)) :
    ∫⁻ b, (∫⁻ x in openSquare 0 1, ‖F b x‖ₑ) ∂μ ≤ ENNReal.ofReal (2 * ε) := by
  have := isProbability_cell 0
  have h1 : ∀ b, ∫⁻ x in openSquare 0 1, ‖F b x‖ₑ ≤
      ENNReal.ofReal ε⁻¹ * (∫⁻ x in openSquare 0 1, ‖F b x‖ₑ ^ 2) + ENNReal.ofReal ε := fun b => by
    have h2 : ∀ x, ‖F b x‖ₑ ≤ ENNReal.ofReal ε⁻¹ * ‖F b x‖ₑ ^ 2 + ENNReal.ofReal ε := fun x => by
      simpa using mul_le_add_sq ‖F b x‖ₑ 1 (inv_pos.2 hε)
    refine (lintegral_mono h2).trans_eq ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const, measure_univ, mul_one]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const, measure_univ, mul_one]
  calc _ ≤ ENNReal.ofReal ε⁻¹ * ENNReal.ofReal (ε ^ 2) + ENNReal.ofReal ε := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hε.le]
      congr 1; field_simp; ring

end PlanarDrift.FlowComparison

end
