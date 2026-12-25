module

public import Mathlib.MeasureTheory.Integral.Prod

/-! Minkowski's inequality for integrals in `L²`, as it is used at §9.1: the
norm of an integral is at most the integral of the norms. -/

public section

open MeasureTheory
open scoped ENNReal

namespace PlanarDrift.DensOctave

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} {ν : Measure α}

lemma eLpNorm_two_sq {E : Type*} [NormedAddCommGroup E] {f : Ω → E}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) (f := f) (by norm_num) hf
  simpa using h

/-- Minkowski's inequality in `L²` for functions with values in `[0,∞]`. -/
lemma lintegral_sq_le [SFinite μ] [SFinite ν] {F : Ω → α → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω, (∫⁻ x, F ω x ∂ν) ^ 2 ∂μ ≤ (∫⁻ x, (∫⁻ ω, F ω x ^ 2 ∂μ) ^ (1 / 2 : ℝ) ∂ν) ^ 2 := by
  have m1 (x : α) : Measurable fun ω => F ω x := hF.of_uncurry_right
  have m2 (ω : Ω) : Measurable (F ω) := hF.of_uncurry_left
  have m3 : Measurable fun p : (Ω × α) × α => F p.1.1 p.1.2 * F p.1.1 p.2 :=
    (hF.comp measurable_fst).mul (hF.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd))
  have m4 : Measurable fun x => (∫⁻ ω, F ω x ^ 2 ∂μ) ^ (1 / 2 : ℝ) :=
    ((hF.pow_const 2).lintegral_prod_left').pow_const _
  have cs (x y : α) : ∫⁻ ω, F ω x * F ω y ∂μ ≤
      (∫⁻ ω, F ω x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ ω, F ω y ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (m1 x).aemeasurable (m1 y).aemeasurable
    simpa only [Pi.mul_apply, ENNReal.rpow_ofNat] using h
  calc ∫⁻ ω, (∫⁻ x, F ω x ∂ν) ^ 2 ∂μ
      = ∫⁻ ω, ∫⁻ x, ∫⁻ y, F ω x * F ω y ∂ν ∂ν ∂μ := by
        refine lintegral_congr fun ω => ?_
        simp only [lintegral_const_mul _ (m2 ω), lintegral_mul_const _ (m2 ω), sq]
    _ = ∫⁻ x, ∫⁻ ω, ∫⁻ y, F ω x * F ω y ∂ν ∂μ ∂ν :=
        lintegral_lintegral_swap m3.lintegral_prod_right'.aemeasurable
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ ω, F ω x * F ω y ∂μ ∂ν ∂ν := by
        refine lintegral_congr fun x => lintegral_lintegral_swap ?_
        exact (m3.comp (f := fun p : Ω × α => ((p.1, x), p.2)) (by fun_prop)).aemeasurable
    _ ≤ ∫⁻ x, ∫⁻ y, (∫⁻ ω, F ω x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ ω, F ω y ^ 2 ∂μ) ^ (1 / 2 : ℝ) ∂ν ∂ν :=
        lintegral_mono fun x => lintegral_mono fun y => cs x y
    _ = _ := by
        simp only [lintegral_const_mul _ m4, lintegral_mul_const _ m4]
        rw [sq (∫⁻ x, _ ∂ν)]

/-- Minkowski's inequality: the norm of an integral in `L²`, with a bound `N x` of the norm of the
integrand at almost every `x`. -/
lemma eLpNorm_integral_le [SFinite μ] [SFinite ν] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Ω → α → E}
    (hF : StronglyMeasurable (Function.uncurry F)) {N : α → ℝ≥0∞}
    (hN : ∀ᵐ x ∂ν, ∫⁻ ω, ‖F ω x‖ₑ ^ 2 ∂μ ≤ N x ^ 2) :
    eLpNorm (fun ω => ∫ x, F ω x ∂ν) 2 μ ≤ ∫⁻ x, N x ∂ν := by
  have hm : AEStronglyMeasurable (fun ω => ∫ x, F ω x ∂ν) μ :=
    hF.integral_prod_right'.aestronglyMeasurable
  refine (ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).1 ?_
  rw [eLpNorm_two_sq hm]
  calc _ ≤ ∫⁻ ω, (∫⁻ x, ‖F ω x‖ₑ ∂ν) ^ 2 ∂μ := lintegral_mono fun ω => by
        gcongr; exact enorm_integral_le_lintegral_enorm _
    _ ≤ (∫⁻ x, (∫⁻ ω, ‖F ω x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ∂ν) ^ 2 := lintegral_sq_le hF.enorm
    _ ≤ _ := by
        gcongr 1
        refine lintegral_mono_ae ?_
        filter_upwards [hN] with x hx
        calc _ ≤ (N x ^ 2) ^ (1 / 2 : ℝ) := by gcongr
          _ = N x := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            norm_num

end PlanarDrift.DensOctave
