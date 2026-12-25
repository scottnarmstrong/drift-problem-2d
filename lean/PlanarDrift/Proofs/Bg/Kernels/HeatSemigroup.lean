module

public import PlanarDrift.Statements.Bg.Kernels
public import PlanarDrift.Proofs.Bg.Kernels.HeatBasic

/-! `Bg.HeatSemigroup` (§11.1): the semigroup property by completing the square, and the
convergence to the identity by scaling and dominated convergence. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Kernels

/-- Completing the square. -/
theorem heat_mul_heat {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Plane) :
    heat s (x - y) * heat t y =
      heat (s + t) x * heat (s * t / (s + t)) (y - (t / (s + t)) • x) := by
  have hp := Real.pi_pos.ne'
  have hst : s + t ≠ 0 := by positivity
  have e : ‖x - y‖ ^ 2 / (4 * s) + ‖y‖ ^ 2 / (4 * t) = ‖x‖ ^ 2 / (4 * (s + t)) +
      ‖y - (t / (s + t)) • x‖ ^ 2 / (4 * (s * t / (s + t))) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, real_inner_smul_right, mul_pow,
      Real.norm_eq_abs, sq_abs, real_inner_comm y x]
    field_simp
    ring
  have e' : Real.exp (-(‖x - y‖ ^ 2 / (4 * s))) * Real.exp (-(‖y‖ ^ 2 / (4 * t))) =
      Real.exp (-(‖x‖ ^ 2 / (4 * (s + t)))) *
        Real.exp (-(‖y - (t / (s + t)) • x‖ ^ 2 / (4 * (s * t / (s + t))))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith
  unfold heat
  rw [mul_mul_mul_comm, e', mul_mul_mul_comm (4 * Real.pi * (s + t))⁻¹]
  congr 1
  field_simp

theorem integral_heat_mul_heat {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Plane) :
    ∫ y, heat s (x - y) * heat t y = heat (s + t) x := by
  simp_rw [heat_mul_heat hs ht x]
  rw [integral_const_mul, integral_sub_right_eq_self (heat (s * t / (s + t))),
    integral_heat (by positivity), mul_one]

/-- Scaling of the space variable to the unit of length `r`. -/
theorem heat_smul {t r : ℝ} (hr : r ≠ 0) (x : Plane) :
    heat t (r • x) = (r ^ 2)⁻¹ * heat (t / r ^ 2) x := by
  unfold heat
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc]
  congr 1
  · field_simp
  · congr 2; field_simp

theorem integral_heat_mul_eq {t : ℝ} (ht : 0 < t) (f : Plane → ℝ) (x : Plane) :
    ∫ y, heat t (x - y) * f y = ∫ z, heat 1 z * f (x - √t • z) := by
  have h0 : √t ≠ 0 := by positivity
  rw [← integral_sub_left_eq_self (fun y => heat t (x - y) * f y) volume x]
  simp only [sub_sub_cancel]
  have := Measure.integral_comp_smul (volume : Measure Plane) (fun y => heat t y * f (x - y)) √t
  simp only [heat_smul h0, Real.sq_sqrt ht.le, div_self ht.ne', finrank_euclideanSpace,
    Fintype.card_fin, mul_assoc, integral_const_mul, smul_eq_mul] at this
  rw [abs_of_pos (by positivity)] at this
  exact (mul_left_cancel₀ (inv_ne_zero ht.ne') this).symm

theorem tendsto_integral_heat_mul {f : Plane → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (x : Plane) :
    Tendsto (fun t => ∫ y, heat t (x - y) * f y) (𝓝[>] 0) (𝓝 (f x)) := by
  have h1 : Tendsto (fun t : ℝ => ∫ z, heat 1 z * f (x - √t • z)) (𝓝[>] 0)
      (𝓝 (∫ z, heat 1 z * f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => heat 1 z * B)
      (.of_forall fun t => ?_) (.of_forall fun t => .of_forall fun z => ?_)
      ((integrable_heat one_pos).mul_const B) (.of_forall fun z => ?_)
    · exact ((continuous_heat 1).mul (hf.comp (by fun_prop))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heat_pos one_pos z)]
      exact mul_le_mul_of_nonneg_left (hB _) (heat_nonneg one_pos z)
    · have h2 : Continuous fun t : ℝ => heat 1 z * f (x - √t • z) :=
        continuous_const.mul (hf.comp (by fun_prop))
      have h3 := h2.tendsto 0
      simp only [Real.sqrt_zero, zero_smul, sub_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
  rw [integral_mul_const, integral_heat one_pos, one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (integral_heat_mul_eq ht f x).symm

end Kernels

theorem Bg.HeatSemigroup.proof : Bg.HeatSemigroup.Stmt :=
  ⟨fun t ht => ⟨Kernels.contDiff_heat t, Kernels.heat_pos ht, Kernels.integrable_heat ht,
      Kernels.integral_heat ht⟩,
    fun _ _ hs ht x => Kernels.integral_heat_mul_heat hs ht x,
    fun _ ht x => Kernels.hasDerivAt_heat ht x,
    fun _ hf ⟨_, hB⟩ x => Kernels.tendsto_integral_heat_mul hf hB x⟩

end PlanarDrift
