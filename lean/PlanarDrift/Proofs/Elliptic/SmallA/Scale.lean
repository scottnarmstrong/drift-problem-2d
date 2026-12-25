module

public import PlanarDrift.Proofs.Elliptic.SmallA.Conv
public import PlanarDrift.Proofs.Bg.Kernels.YukawaModulus
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! Section 5, tools (§5.1): the kernel of `(r⁻²-Δ)⁻¹` in units of `r`, and the first moments
of the kernel `G_r` and of its gradient. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.SmallA

variable {r : ℝ}

theorem yukawa_unit (hr : 0 < r) (x : Plane) : yukawa (r ^ 2)⁻¹ x = yukawa 1 (r⁻¹ • x) := by
  rw [Kernels.yukawa_scale (by positivity), sqrt_inv_sq hr]

theorem gradient_yukawa_unit (hr : 0 < r) (x : Plane) :
    ∇ (yukawa (r ^ 2)⁻¹) x = r⁻¹ • ∇ (yukawa 1) (r⁻¹ • x) := by
  have h : yukawa (r ^ 2)⁻¹ = fun x => yukawa 1 (r⁻¹ • x) := funext (yukawa_unit hr)
  rw [h, gradient, fderiv_comp_smul, gradient]
  exact (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.toLinearEquiv.map_smul _ _

theorem integral_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (F : Plane → E) : ∫ x, F (r⁻¹ • x) = r ^ 2 • ∫ x, F x := by
  rw [Measure.integral_comp_inv_smul]
  simp

theorem integrable_unit {E : Type*} [NormedAddCommGroup E] (hr : 0 < r)
    {F : Plane → E} (hF : Integrable F) : Integrable fun x => F (r⁻¹ • x) :=
  hF.comp_smul (by positivity)

theorem integrable_norm_mul_yukawa : Integrable fun x : Plane => ‖x‖ * yukawa 1 x := by
  refine ((Kernels.integrable_norm_rpow_mul_exp (a := -(3 / 4)) (c := 1 / 4) (by norm_num)
    (by norm_num)).const_mul ((4 * Real.pi)⁻¹ * 28 * (1 + 1 / (1 / 4)))).mono'
    (continuous_norm.aestronglyMeasurable.mul
      (Kernels.integrable_yukawa one_pos).aestronglyMeasurable)
    (Kernels.ae_ne_zero.mono fun x hx => ?_)
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h := Kernels.yukawa_le_rpow (a := 1 / 4) (by norm_num) le_rfl one_pos hx
  rw [Real.sqrt_one, one_mul] at h
  rw [Real.norm_of_nonneg (mul_nonneg hx0.le (Kernels.yukawa_nonneg _ _))]
  refine (mul_le_mul_of_nonneg_left h hx0.le).trans (le_of_eq ?_)
  have h1 : ‖x‖ ^ (-(-(3 / 4)) : ℝ) = ‖x‖ * ‖x‖ ^ (-(1 / 4) : ℝ) := by
    conv_rhs => rw [← Real.rpow_one_add' hx0.le (by norm_num)]
    norm_num
  rw [h1]
  ring_nf

theorem exists_gradient_le : ∃ C : ℝ, 0 < C ∧ ∀ x : Plane, x ≠ 0 →
    ‖∇ (yukawa 1) x‖ ≤ C * (‖x‖⁻¹ * Real.exp (-(1 / 2 * ‖x‖))) := by
  obtain ⟨C, hC, h⟩ := Kernels.exists_iteratedFDeriv_yukawa_le (n := 1) le_rfl
  refine ⟨C, hC, fun x hx => ?_⟩
  rw [Basic.norm_gradient_eq_iteratedFDeriv]
  refine (h 1 x one_pos hx).trans (le_of_eq ?_)
  rw [pow_one, Real.sqrt_one]
  ring_nf

theorem integrable_norm_mul_gradient :
    Integrable fun x : Plane => ‖x‖ * ‖∇ (yukawa 1) x‖ := by
  obtain ⟨C, hC, h⟩ := exists_gradient_le
  refine ((Kernels.integrable_norm_rpow_mul_exp (a := 0) (c := 1 / 2) (by norm_num)
    (by norm_num)).const_mul C).mono'
    (continuous_norm.aestronglyMeasurable.mul
      (Kernels.integrable_gradient_yukawa one_pos).aestronglyMeasurable.norm)
    (Kernels.ae_ne_zero.mono fun x hx => ?_)
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h x hx) hx0.le).trans (le_of_eq ?_)
  rw [neg_zero, Real.rpow_zero]
  field_simp

/-- The first moments of `G_r` and of the gradient of the kernel of `(r⁻²-Δ)⁻¹`. -/
theorem exists_moments : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
    Integrable (fun x : Plane => ‖x‖ * smoothing r x) ∧
    Integrable (fun x : Plane => ‖x‖ * ‖∇ (yukawa (r ^ 2)⁻¹) x‖) ∧
    ∫ x : Plane, ‖x‖ * ‖∇ (yukawa (r ^ 2)⁻¹) x‖ ≤ C * r ^ 2 := by
  refine ⟨(∫ x : Plane, ‖x‖ * ‖∇ (yukawa 1) x‖) + 1, by positivity, fun r hr => ?_⟩
  have h1 : (fun x : Plane => ‖x‖ * smoothing r x) =
      fun x => r⁻¹ * (‖r⁻¹ • x‖ * yukawa 1 (r⁻¹ • x)) := by
    funext x
    rw [smoothing, yukawa_unit hr, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have h2 : (fun x : Plane => ‖x‖ * ‖∇ (yukawa (r ^ 2)⁻¹) x‖) =
      fun x => ‖r⁻¹ • x‖ * ‖∇ (yukawa 1) (r⁻¹ • x)‖ := by
    funext x
    rw [gradient_yukawa_unit hr, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  rw [h1, h2]
  refine ⟨(integrable_unit hr integrable_norm_mul_yukawa).const_mul _,
    integrable_unit hr integrable_norm_mul_gradient, ?_⟩
  rw [integral_unit r fun x : Plane => ‖x‖ * ‖∇ (yukawa 1) x‖, smul_eq_mul]
  nlinarith [sq_nonneg r]

end PlanarDrift.SmallA
