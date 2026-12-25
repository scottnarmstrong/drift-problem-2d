module

public import PlanarDrift.Proofs.Bg.Basic.Laplacian
public import PlanarDrift.Defs.Resolvent
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The heat kernel of the plane, towards `Bg.HeatSemigroup` (§11.1): smoothness, integral one,
first and second derivatives, the heat equation. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Kernels

theorem heat_pos {t : ℝ} (ht : 0 < t) (x : Plane) : 0 < heat t x := by
  unfold heat; positivity

theorem heat_nonneg {t : ℝ} (ht : 0 < t) (x : Plane) : 0 ≤ heat t x := (heat_pos ht x).le

theorem heat_neg (t : ℝ) (x : Plane) : heat t (-x) = heat t x := by simp [heat]

theorem heat_eq (t : ℝ) :
    heat t = fun x => (4 * Real.pi * t)⁻¹ * Real.exp (-(4 * t)⁻¹ * ‖x‖ ^ 2) := by
  funext x; unfold heat; congr 2; ring

theorem contDiff_heat (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (heat t) := by
  rw [heat_eq]
  exact contDiff_const.mul (contDiff_const.mul (contDiff_norm_sq ℝ)).exp

theorem continuous_heat (t : ℝ) : Continuous (heat t) := (contDiff_heat t).continuous

theorem integral_heat {t : ℝ} (ht : 0 < t) : ∫ x, heat t x = 1 := by
  rw [heat_eq, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Plane) (by positivity)]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  norm_num
  have := Real.pi_pos.ne'
  field_simp

theorem integrable_heat {t : ℝ} (ht : 0 < t) : Integrable (heat t) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_heat ht]; exact one_ne_zero

theorem hasFDerivAt_heat (t : ℝ) (x : Plane) :
    HasFDerivAt (heat t) ((-(2 * t)⁻¹ * heat t x) • innerSL ℝ x) x := by
  rw [heat_eq]
  have h1 : HasFDerivAt (fun y : Plane => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  refine (((h1.const_mul (-(4 * t)⁻¹)).exp).const_mul (4 * Real.pi * t)⁻¹).congr_fderiv ?_
  ext v
  simp only [smul_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  simp
  ring

theorem fderiv_heat_apply (t : ℝ) (x v : Plane) :
    fderiv ℝ (heat t) x v = -(2 * t)⁻¹ * heat t x * ⟪x, v⟫ := by
  rw [(hasFDerivAt_heat t x).fderiv]; rfl

theorem gradient_heat (t : ℝ) (x : Plane) : ∇ (heat t) x = (-(2 * t)⁻¹ * heat t x) • x := by
  refine ext_inner_right ℝ fun v => ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, fderiv_heat_apply, real_inner_smul_left]

theorem norm_gradient_heat {t : ℝ} (ht : 0 < t) (x : Plane) :
    ‖∇ (heat t) x‖ = (2 * t)⁻¹ * (‖x‖ * heat t x) := by
  rw [gradient_heat, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (heat_pos ht x),
    abs_of_pos (by positivity)]
  ring

theorem fderiv_fderiv_heat_apply (t : ℝ) (x v : Plane) :
    fderiv ℝ (fderiv ℝ (heat t)) x v v =
      heat t x * ((2 * t)⁻¹ ^ 2 * ⟪x, v⟫ ^ 2 - (2 * t)⁻¹ * ‖v‖ ^ 2) := by
  have h0 : DifferentiableAt ℝ (fderiv ℝ (heat t)) x :=
    ((contDiff_heat t).fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero x
  have h1 : fderiv ℝ (fderiv ℝ (heat t)) x v v = fderiv ℝ (fun y => fderiv ℝ (heat t) y v) x v := by
    rw [fderiv_clm_apply h0 (differentiableAt_const v)]; simp
  rw [h1]
  have h2 : (fun y => fderiv ℝ (heat t) y v) = fun y => (-(2 * t)⁻¹ * heat t y) * ⟪v, y⟫ := by
    funext y; rw [fderiv_heat_apply, real_inner_comm]
  have h3 : HasFDerivAt (fun y : Plane => ⟪v, y⟫) (innerSL ℝ v) x := (innerSL ℝ v).hasFDerivAt
  have h4 := (((hasFDerivAt_heat t x).const_mul (-(2 * t)⁻¹)).mul h3).fderiv
  rw [h2]
  refine (congrArg (fun L : Plane →L[ℝ] ℝ => L v) h4).trans ?_
  simp [real_inner_comm v x]
  ring

theorem laplacian_heat (t : ℝ) (x : Plane) :
    Δ (heat t) x = heat t x * ((2 * t)⁻¹ ^ 2 * ‖x‖ ^ 2 - t⁻¹) := by
  rw [Basic.laplacian_eq_sum]
  simp only [fderiv_fderiv_heat_apply, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq]
  simp [EuclideanSpace.inner_single_right]
  ring

theorem hasDerivAt_heat {t : ℝ} (ht : 0 < t) (x : Plane) :
    HasDerivAt (fun s => heat s x) (Δ (heat t) x) t := by
  have ht' := ht.ne'
  have hp := Real.pi_pos.ne'
  have h1 : HasDerivAt (fun s : ℝ => (4 * Real.pi * s)⁻¹) (-(4 * Real.pi) / (4 * Real.pi * t) ^ 2)
      t := by
    exact (((hasDerivAt_id t).const_mul (4 * Real.pi)).inv (by simp [hp, ht'])).congr_deriv
      (by simp)
  have h2 : HasDerivAt (fun s : ℝ => -(‖x‖ ^ 2 / (4 * s))) (‖x‖ ^ 2 * 4 / (4 * t) ^ 2) t := by
    have := ((hasDerivAt_const t (‖x‖ ^ 2)).div ((hasDerivAt_id t).const_mul 4)
      (by simpa using ht')).neg
    refine this.congr_deriv ?_
    simp; ring
  refine (h1.mul h2.exp).congr_deriv ?_
  rw [laplacian_heat]
  unfold heat
  field_simp
  ring

end PlanarDrift.Kernels
