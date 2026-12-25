module

public import PlanarDrift.Defs.Residual
public import PlanarDrift.Proofs.Model.SetupSpace
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! The functional `φ ↦ ∫ 𝐟·φ` is linear on test fields, if the density is continuous. -/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace PlanarDrift.ResParams

lemma integrable_rhs_parts {S : Scales} {b : Drift} (hρ : Continuous (density S.η b S.r))
    {φ : Plane → Plane} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (fun y => ⟪rescale 0 S.r
        (fun y => (S.r * S.η * density S.η b S.r y) • b y) y, φ y⟫ +
      rescale 0 S.r (fun y => (S.σ - 1) * density S.η b S.r y) y * divergence φ y) := by
  have hrb : Continuous fun y : Plane => density S.η b S.r (0 + S.r • y) :=
    hρ.comp (continuous_const.add (continuous_const_smul S.r))
  have hfd := hφ.continuous_fderiv one_ne_zero
  have hdiv : Continuous (divergence φ) := by
    unfold divergence
    exact ((PiLp.continuous_apply 2 _ 0).comp (hfd.clm_apply continuous_const)).add
      ((PiLp.continuous_apply 2 _ 1).comp (hfd.clm_apply continuous_const))
  have hdc : HasCompactSupport (divergence φ) := by
    refine HasCompactSupport.intro hc.isCompact fun y hy => ?_
    simp [divergence, fderiv_of_notMem_tsupport ℝ hy]
  refine Integrable.add ?_ ?_
  · have hb : Measurable fun y : Plane => b (0 + S.r • y) :=
      (Drift.measurable_coe b).comp (by fun_prop)
    have hm : AEStronglyMeasurable (fun y => ⟪rescale 0 S.r
        (fun y => (S.r * S.η * density S.η b S.r y) • b y) y, φ y⟫) :=
      (Measurable.inner (𝕜 := ℝ) (f := fun y : Plane =>
        (S.r * S.η * density S.η b S.r (0 + S.r • y)) • b (0 + S.r • y))
        ((hrb.measurable.const_mul _).smul hb) hφ.continuous.measurable).aestronglyMeasurable
    have hg : Integrable fun y : Plane =>
        |S.r * S.η| * |density S.η b S.r (0 + S.r • y)| * ‖φ y‖ :=
      ((continuous_const.mul hrb.abs).mul hφ.continuous.norm).integrable_of_hasCompactSupport
        hc.norm.mul_left
    refine hg.mono' hm (Filter.Eventually.of_forall fun y => ?_)
    refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [rescale, norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (by positivity) (Drift.norm_value_le b _)
  · exact ((continuous_const.mul hrb).mul hdiv).integrable_of_hasCompactSupport hdc.mul_left

/-- `∫ 𝐟·φ` for a finite sum of test fields. -/
lemma rhs_sum {ι : Type*} {S : Scales} {b : Drift} (hρ : Continuous (density S.η b S.r))
    (F : Finset ι) (ψ : ι → Plane → Plane) (φ : Plane → Plane)
    (hψ : ∀ i ∈ F, ContDiff ℝ 1 (ψ i) ∧ HasCompactSupport (ψ i))
    (hsum : φ = fun y => ∑ i ∈ F, ψ i y) : S.rhs b φ = ∑ i ∈ F, S.rhs b (ψ i) := by
  have e : ∀ χ : Plane → Plane, S.rhs b χ = ∫ y, (⟪rescale 0 S.r
      (fun y => (S.r * S.η * density S.η b S.r y) • b y) y, χ y⟫ +
      rescale 0 S.r (fun y => (S.σ - 1) * density S.η b S.r y) y * divergence χ y) :=
    fun _ => rfl
  simp_rw [e]
  rw [← integral_finsetSum F fun i hi => integrable_rhs_parts hρ (hψ i hi).1 (hψ i hi).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hd : ∀ i ∈ F, DifferentiableAt ℝ (ψ i) y := fun i hi =>
    ((hψ i hi).1.differentiable one_ne_zero).differentiableAt
  have h1 : fderiv ℝ φ y = ∑ i ∈ F, fderiv ℝ (ψ i) y := by
    rw [hsum]; exact fderiv_fun_sum hd
  have h2 : divergence φ y = ∑ i ∈ F, divergence (ψ i) y := by
    simp only [divergence, h1, FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum,
      Finset.sum_add_distrib]
  simp only [h2]
  rw [hsum]
  simp only [inner_sum, Finset.mul_sum, Finset.sum_add_distrib]

lemma rhs_smul {S : Scales} {b : Drift} {φ : Plane → Plane} (hφ : Differentiable ℝ φ) (c : ℝ) :
    S.rhs b (fun y => c • φ y) = c * S.rhs b φ := by
  have e : ∀ χ : Plane → Plane, S.rhs b χ = ∫ y, (⟪rescale 0 S.r
      (fun y => (S.r * S.η * density S.η b S.r y) • b y) y, χ y⟫ +
      rescale 0 S.r (fun y => (S.σ - 1) * density S.η b S.r y) y * divergence χ y) :=
    fun _ => rfl
  simp_rw [e]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have h2 : divergence (fun z => c • φ z) y = c * divergence φ y := by
    simp only [divergence, fderiv_fun_const_smul (hφ y) c, smul_apply, PiLp.smul_apply,
      smul_eq_mul, mul_add]
  simp only [h2, real_inner_smul_right]
  ring

end PlanarDrift.ResParams
