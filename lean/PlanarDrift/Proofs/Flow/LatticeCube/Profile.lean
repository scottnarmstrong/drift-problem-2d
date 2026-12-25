module

public import PlanarDrift.Proofs.Bg.Kernels.YukawaBasic
public import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral

/-! The radial profile of the gradient of the kernel, for `Flow.LatticeCube.Stmt` (§7.6):
`∇ (yukawa θ) x = -|x|⁻² P(√θ |x|) x`, where `P` is continuous, `P(0) = (2π)⁻¹`, and `P` tends to
zero at infinity. By Frullani's integral, the integral over the plane of the difference of
`|∇G|² x·∇G / 2` at two values of `θ` is `-(16π²)⁻¹ log (b/a)`. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.LatticeCube

open Kernels

/-- The profile `P`. -/
@[expose] noncomputable def profile (r : ℝ) : ℝ :=
  (8 * Real.pi)⁻¹ * ∫ s in Ioi (0 : ℝ),
    Real.exp (-(r ^ 2 * s)) * (s ^ (-2 : ℝ) * Real.exp (-(1 / 4 / s)))

/-- The function `|∇G|² x·∇G / 2` for `G = yukawa θ`. -/
@[expose] noncomputable def cubic (θ : ℝ) (x : Plane) : ℝ :=
  1 / 2 * (∑ j, (∇ (yukawa θ) x) j ^ 2) * ∑ j, x j * (∇ (yukawa θ) x) j

theorem gradient_yukawa_eq_profile {θ : ℝ} (hθ : 0 < θ) {x : Plane} (hx : x ≠ 0) :
    ∇ (yukawa θ) x = (-(profile (√θ * ‖x‖) / ‖x‖ ^ 2)) • x := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hp := Real.pi_pos
  rw [(gradient_yukawa hθ hx).2]
  simp_rw [gradient_heat, smul_smul]
  rw [integral_smul_const]
  congr 1
  have h := integral_comp_mul_left_Ioi
    (fun t => Real.exp (-(θ * t)) * (-(2 * t)⁻¹ * heat t x)) 0 (b := ‖x‖ ^ 2) (by positivity)
  rw [mul_zero, smul_eq_mul, inv_mul_eq_div, eq_div_iff (by positivity)] at h
  rw [← h, profile, ← neg_div, ← mul_neg, ← integral_neg, ← integral_const_mul,
    ← integral_mul_const, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
  have e1 : (√θ * ‖x‖) ^ 2 * s = θ * (‖x‖ ^ 2 * s) := by
    rw [mul_pow, Real.sq_sqrt hθ.le]; ring
  have e2 : ‖x‖ ^ 2 / (4 * (‖x‖ ^ 2 * s)) = 1 / 4 / s := by field_simp
  have e3 : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by rw [Real.rpow_neg hs.le, Real.rpow_two]
  simp only [heat, e1, e2, e3]
  field_simp
  norm_num

private theorem integrable_weight :
    IntegrableOn (fun s : ℝ => s ^ (-2 : ℝ) * Real.exp (-(1 / 4 / s))) (Ioi 0) :=
  integrableOn_rpow_mul_exp (by norm_num) (by norm_num)

private theorem integral_weight :
    ∫ s in Ioi (0 : ℝ), s ^ (-2 : ℝ) * Real.exp (-(1 / 4 / s)) = 4 := by
  have h := integral_comp_rpow_Ioi (fun y : ℝ => Real.exp (-(1 / 4 * y))) (p := -1) (by norm_num)
  rw [integral_exp_neg_mul_Ioi (by norm_num)] at h
  norm_num at h
  refine Eq.trans ?_ h
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
  simp only [Real.rpow_neg_one]
  norm_num [div_eq_mul_inv]

private theorem norm_integrand_le (r : ℝ) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ‖Real.exp (-(r ^ 2 * s)) * (s ^ (-2 : ℝ) * Real.exp (-(1 / 4 / s)))‖ ≤
        s ^ (-2 : ℝ) * Real.exp (-(1 / 4 / s)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hs
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))

theorem continuous_profile : Continuous profile := by
  refine continuous_const.mul (continuous_of_dominated (fun r => ?_) norm_integrand_le
    integrable_weight (.of_forall fun s => by fun_prop))
  exact (by fun_prop : Measurable _).aestronglyMeasurable

theorem profile_zero : profile 0 = (2 * Real.pi)⁻¹ := by
  have hp := Real.pi_pos
  have e : ∫ s in Ioi (0 : ℝ),
      Real.exp (-((0 : ℝ) ^ 2 * s)) * (s ^ (-2 : ℝ) * Real.exp (-(1 / 4 / s))) = 4 := by
    refine Eq.trans ?_ integral_weight
    simp
  rw [profile, e]
  field_simp
  norm_num

theorem tendsto_profile_atTop : Tendsto profile atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => ∫ s in Ioi (0 : ℝ),
      Real.exp (-(r ^ 2 * s)) * (s ^ (-2 : ℝ) * Real.exp (-(1 / 4 / s)))) atTop
      (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun r => (by fun_prop : Measurable _).aestronglyMeasurable)
      (.of_forall norm_integrand_le) integrable_weight ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have h1 : Tendsto (fun r : ℝ => r ^ 2 * s) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_mul_const hs0
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).mul_const
      (s ^ (-2 : ℝ) * Real.exp (-(1 / 4 / s)))
  have h2 := h.const_mul (8 * Real.pi)⁻¹
  rw [integral_zero, mul_zero] at h2
  exact h2

theorem cubic_eq_profile {θ : ℝ} (hθ : 0 < θ) {x : Plane} (hx : x ≠ 0) :
    cubic θ x = -(1 / 2) * profile (√θ * ‖x‖) ^ 3 / ‖x‖ ^ 2 := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [cubic, gradient_yukawa_eq_profile hθ hx]
  simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  set c := profile (√θ * ‖x‖)
  calc _ = -(1 / 2) * (c / ‖x‖ ^ 2) ^ 3 * (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by ring
    _ = _ := by rw [← e]; field_simp

/-- The integral of Frullani for the function `|∇G|² x·∇G / 2`. -/
theorem integral_cubic_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hi : Integrable fun x => cubic a x - cubic b x) :
    ∫ x, (cubic a x - cubic b x) = -((16 * Real.pi ^ 2)⁻¹ * Real.log (b / a)) := by
  have hp := Real.pi_pos
  let f : ℝ → ℝ := fun r => -(1 / 2) * (profile (√a * r) ^ 3 - profile (√b * r) ^ 3) / r ^ 2
  have e : (fun x => cubic a x - cubic b x) =ᵐ[volume] fun x : Plane => f ‖x‖ := by
    filter_upwards [ae_ne_zero] with x hx
    rw [cubic_eq_profile ha hx, cubic_eq_profile hb hx]
    simp only [f]
    ring
  have hf := (integrable_fun_norm_addHaar (volume : Measure Plane)).1 (hi.congr e)
  have e1 : ∀ r ∈ Ioi (0 : ℝ), r ^ (Module.finrank ℝ Plane - 1) • f r =
      -(1 / 2) * (r⁻¹ • (profile (√a * r) ^ 3 - profile (√b * r) ^ 3)) := fun r hr => by
    have hr0 : r ≠ 0 := (mem_Ioi.1 hr).ne'
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul,
      f]
    field_simp
  have hf' := hf.congr_fun e1 measurableSet_Ioi
  have hf2 : IntegrableOn (fun r => r⁻¹ • (profile (√a * r) ^ 3 - profile (√b * r) ^ 3))
      (Ioi 0) := by
    refine IntegrableOn.congr_fun (Integrable.const_mul hf' (-2)) (fun r _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul]
    ring
  have hc : Continuous fun r => profile r ^ 3 := continuous_profile.pow 3
  have h0 : Tendsto (fun r => profile r ^ 3) (𝓝[>] 0) (𝓝 ((2 * Real.pi)⁻¹ ^ 3)) := by
    rw [← profile_zero]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun r => profile r ^ 3) atTop (𝓝 0) := by
    simpa using tendsto_profile_atTop.pow 3
  have hF := Frullani.integral_Ioi_eq (hc.locallyIntegrable.locallyIntegrableOn _)
    (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb) h0 h1 hf2
  rw [integral_congr_ae e, integral_fun_norm_addHaar, setIntegral_congr_fun measurableSet_Ioi e1,
    integral_const_mul, hF, Measure.real, EuclideanSpace.volume_ball_fin_two,
    ← Real.sqrt_div hb.le, Real.log_sqrt (by positivity)]
  simp [hp.le]
  field_simp
  ring

end PlanarDrift.LatticeCube
