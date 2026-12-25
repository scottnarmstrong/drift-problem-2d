module

public import PlanarDrift.Proofs.Bg.Kernels.HeatBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Integrals of radial functions in the plane: powers with an exponential weight, and the first
moment of the heat kernel, `∫ |x| heat t = √(πt)`. Used for `Bg.YukawaBasic` (§5.1). -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.Kernels

theorem integrable_norm_rpow_mul_exp {a c : ℝ} (ha : a < 2) (hc : 0 < c) :
    Integrable fun x : Plane => ‖x‖ ^ (-a) * Real.exp (-(c * ‖x‖)) := by
  rw [integrable_fun_norm_addHaar volume (f := fun r : ℝ => r ^ (-a) * Real.exp (-(c * r)))]
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1 - a) (p := 1) (b := c) (by linarith)
    one_pos hc).congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, Real.rpow_one,
    smul_eq_mul, neg_mul]
  rw [← mul_assoc, sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]

theorem integral_norm_mul_heat {t : ℝ} (ht : 0 < t) :
    ∫ x : Plane, ‖x‖ * heat t x = √(Real.pi * t) := by
  have h := integral_fun_norm_addHaar (volume : Measure Plane)
    (fun r : ℝ => r * ((4 * Real.pi * t)⁻¹ * Real.exp (-(4 * t)⁻¹ * r ^ 2)))
  rw [heat_eq]
  refine h.trans ?_
  have e1 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ Plane - 1) •
      (y * ((4 * Real.pi * t)⁻¹ * Real.exp (-(4 * t)⁻¹ * y ^ 2))) =
      (4 * Real.pi * t)⁻¹ *
          ∫ y in Ioi (0 : ℝ), y ^ (2 : ℝ) * Real.exp (-(4 * t)⁻¹ * y ^ (2 : ℝ)) := by
    rw [← integral_const_mul]
    congr 1; ext y
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul,
      Real.rpow_two]
    ring
  rw [e1, integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) (by positivity)]
  have e2 : Real.Gamma ((2 + 1) / 2) = √Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have e3 : ((4 * t)⁻¹ : ℝ) ^ (-(2 + 1) / 2 : ℝ) = 4 * t * (2 * √t) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      show (-(-(2 + 1) / 2) : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e2, e3, Measure.real, EuclideanSpace.volume_ball_fin_two, Real.sqrt_mul Real.pi_pos.le]
  simp [Real.pi_pos.le]
  field_simp

theorem integrable_norm_mul_heat {t : ℝ} (ht : 0 < t) :
    Integrable fun x : Plane => ‖x‖ * heat t x := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_norm_mul_heat ht]
  have := Real.pi_pos
  positivity

theorem integral_norm_gradient_heat {t : ℝ} (ht : 0 < t) :
    ∫ x, ‖∇ (heat t) x‖ = √Real.pi / 2 * t ^ (-(1 / 2) : ℝ) := by
  simp_rw [norm_gradient_heat ht]
  rw [integral_const_mul, integral_norm_mul_heat ht, Real.sqrt_mul Real.pi_pos.le,
    Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  have h : √t ≠ 0 := by positivity
  have h2 : √t * √t = t := Real.mul_self_sqrt ht.le
  field_simp
  linarith [congrArg (√Real.pi * ·) h2]

theorem continuous_gradient_heat (t : ℝ) : Continuous (∇ (heat t)) := by
  have : ∇ (heat t) = fun x => (-(2 * t)⁻¹ * heat t x) • x := funext (gradient_heat t)
  rw [this]
  exact (continuous_const.mul (continuous_heat t)).smul continuous_id

theorem integrable_gradient_heat {t : ℝ} (ht : 0 < t) : Integrable (∇ (heat t)) := by
  refine ((integrable_norm_mul_heat ht).const_mul (2 * t)⁻¹).mono'
    (continuous_gradient_heat t).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [norm_gradient_heat ht]

end PlanarDrift.Kernels
