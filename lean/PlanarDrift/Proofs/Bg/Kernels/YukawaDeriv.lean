module

public import PlanarDrift.Proofs.Bg.Kernels.HeatDeriv
public import PlanarDrift.Proofs.Bg.Kernels.ParamIntegral
public import PlanarDrift.Proofs.Bg.Kernels.TimeIntegrals

/-! `Bg.YukawaDeriv` (§5.1, §7.6, §10.4): the kernel of `(θ-Δ)⁻¹` is differentiated under the
integral over the time, away from the origin, and `Bg.HeatDeriv` is integrated. -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.Kernels

theorem continuousOn_iteratedFDeriv_heat (n : ℕ) (x : Plane) :
    ContinuousOn (fun t => iteratedFDeriv ℝ n (heat t) x) (Ioi 0) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun y : Plane => Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)) :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).exp
  have h1 : Continuous (iteratedFDeriv ℝ n fun y : Plane => Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)) :=
    h.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have h2 : ContinuousOn (fun t : ℝ => (√t)⁻¹) (Ioi 0) := fun t ht =>
    (Real.continuous_sqrt.continuousAt.inv₀
      (Real.sqrt_pos.2 (mem_Ioi.1 ht)).ne').continuousWithinAt
  have h3 : ContinuousOn (fun t : ℝ => (4 * Real.pi * t)⁻¹) (Ioi 0) := fun t ht =>
    ((continuous_const.mul continuous_id).continuousAt.inv₀
      (mul_pos (mul_pos four_pos Real.pi_pos) (mem_Ioi.1 ht)).ne').continuousWithinAt
  refine (h3.smul ((h2.pow n).smul (h1.comp_continuousOn (h2.smul continuousOn_const)))).congr
    fun t ht => iteratedFDeriv_heat n ht x

/-- The constant in `Bg.HeatDeriv`. -/
theorem exists_iteratedFDeriv_heat_le (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (x : Plane), 0 < t →
    ‖iteratedFDeriv ℝ n (heat t) x‖ ≤
      C * t ^ (-(1 + (n : ℝ) / 2)) * Real.exp (-(‖x‖ ^ 2 / (8 * t))) :=
  ⟨_, by have := Real.pi_pos; positivity, fun _ x ht => norm_iteratedFDeriv_heat_le n ht x⟩

theorem iteratedFDeriv_exp_mul_heat (θ t : ℝ) (n : ℕ) (x : Plane) :
    iteratedFDeriv ℝ n (fun y => Real.exp (-(θ * t)) * heat t y) x =
      Real.exp (-(θ * t)) • iteratedFDeriv ℝ n (heat t) x := by
  have h : ContDiffAt ℝ n (heat t) x :=
    ((contDiff_heat t).of_le (by exact_mod_cast le_top)).contDiffAt
  exact iteratedFDeriv_const_smul_apply' (a := Real.exp (-(θ * t))) h

theorem smoothFamily_yukawa {θ : ℝ} (hθ : 0 < θ) :
    SmoothFamily (volume.restrict (Ioi 0)) (fun t x => Real.exp (-(θ * t)) * heat t x)
      ({0}ᶜ : Set Plane) where
  contDiff t := contDiff_const.mul (contDiff_heat t)
  meas n x _ := by
    simp_rw [iteratedFDeriv_exp_mul_heat]
    exact ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(θ * t))).continuousOn.smul
      (continuousOn_iteratedFDeriv_heat n x)).aestronglyMeasurable measurableSet_Ioi
  bound n x hx := by
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    obtain ⟨C, hC, hb⟩ := exists_iteratedFDeriv_heat_le n
    obtain ⟨A, hA, hA'⟩ := exists_rpow_mul_exp_le (p := 1 + (n : ℝ) / 2) (c := ‖x‖ ^ 2 / 32)
      (by positivity) (by positivity)
    refine ⟨‖x‖ / 2, by positivity, fun t => Real.exp (-(θ * t)) * (C * A),
      (integrableOn_exp_neg_mul_Ioi hθ).mul_const _, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
    have ht : 0 < t := ht
    rw [iteratedFDeriv_exp_mul_heat, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ((hb t y ht).trans ?_) (Real.exp_pos _).le
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hA' t ht)) hC.le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    have h1 : ‖x‖ / 2 ≤ ‖y‖ := by
      have h2 := norm_sub_norm_le x y
      rw [mem_ball, dist_comm, dist_eq_norm] at hy
      linarith
    calc ‖x‖ ^ 2 / 32 / t = (‖x‖ / 2) ^ 2 / (8 * t) := by field_simp; norm_num
      _ ≤ _ := by gcongr

theorem isOpen_compl_zero : IsOpen ({0}ᶜ : Set Plane) := isOpen_compl_singleton

theorem contDiffOn_yukawa {θ : ℝ} (hθ : 0 < θ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (yukawa θ) {0}ᶜ :=
  (smoothFamily_yukawa hθ).contDiffOn isOpen_compl_zero

/-- Differentiation under the integral over the time. -/
theorem iteratedFDeriv_yukawa {θ : ℝ} (hθ : 0 < θ) (n : ℕ) {x : Plane} (hx : x ≠ 0) :
    IntegrableOn (fun t => Real.exp (-(θ * t)) • iteratedFDeriv ℝ n (heat t) x) (Ioi 0) ∧
    iteratedFDeriv ℝ n (yukawa θ) x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) • iteratedFDeriv ℝ n (heat t) x := by
  have h := smoothFamily_yukawa hθ
  have h1 := h.integrable n (x := x) hx
  have h2 := h.iteratedFDeriv_integral isOpen_compl_zero n (x := x) hx
  simp_rw [iteratedFDeriv_exp_mul_heat] at h1 h2
  exact ⟨h1, h2⟩

theorem integrableOn_yukawa {θ : ℝ} (hθ : 0 < θ) {x : Plane} (hx : x ≠ 0) :
    IntegrableOn (fun t => Real.exp (-(θ * t)) * heat t x) (Ioi 0) := by
  have h := (smoothFamily_yukawa hθ).integrable 0 (x := x) hx
  have h1 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Plane) ℝ 0).integrable_comp h
  simp only [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_zero_apply] at h1
  exact h1

theorem gradient_yukawa {θ : ℝ} (hθ : 0 < θ) {x : Plane} (hx : x ≠ 0) :
    IntegrableOn (fun t => Real.exp (-(θ * t)) • ∇ (heat t) x) (Ioi 0) ∧
    ∇ (yukawa θ) x = ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) • ∇ (heat t) x := by
  have h := (smoothFamily_yukawa hθ).fderiv_integral isOpen_compl_zero (x := x) hx
  have e : ∀ t, fderiv ℝ (fun y => Real.exp (-(θ * t)) * heat t y) x =
      Real.exp (-(θ * t)) • fderiv ℝ (heat t) x := fun t =>
    fderiv_const_mul ((contDiff_heat t).differentiable (by simp) x) _
  simp_rw [e] at h
  set L := (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv
  have e2 : ∀ t, Real.exp (-(θ * t)) • ∇ (heat t) x =
      L (Real.exp (-(θ * t)) • fderiv ℝ (heat t) x) := fun t => (map_smul L _ _).symm
  simp_rw [e2]
  refine ⟨L.integrable_comp_iff.2 h.1, ?_⟩
  rw [L.integral_comp_comm]
  exact congrArg L h.2

theorem yukawa_nonneg (θ : ℝ) (x : Plane) : 0 ≤ yukawa θ x :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => mul_nonneg (Real.exp_pos _).le (heat_nonneg ht x)

theorem yukawa_le {θ : ℝ} (hθ : 0 < θ) {x : Plane} (hx : x ≠ 0) :
    yukawa θ x ≤ (4 * Real.pi)⁻¹ * 28 * (1 + Real.posLog (√θ * ‖x‖)⁻¹) *
      Real.exp (-(√θ * ‖x‖ / 2)) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨h1, h2⟩ := integral_log_le hθ hx0
  have hp := Real.pi_pos
  rw [mul_assoc, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h2.trans_eq (mul_assoc _ _ _)) (by positivity))
  rw [← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_yukawa hθ hx) (h1.const_mul _) measurableSet_Ioi
    fun t (ht : 0 < t) => ?_
  unfold heat
  have h3 : Real.exp (-(‖x‖ ^ 2 / (4 * t))) ≤ Real.exp (-(‖x‖ ^ 2 / (8 * t))) := by
    gcongr; norm_num
  calc _ ≤ Real.exp (-(θ * t)) * ((4 * Real.pi * t)⁻¹ * Real.exp (-(‖x‖ ^ 2 / (8 * t)))) := by
        gcongr
    _ = _ := by rw [mul_inv]; ring

theorem exists_iteratedFDeriv_yukawa_le {n : ℕ} (hn : 1 ≤ n) : ∃ C : ℝ, 0 < C ∧
    ∀ (θ : ℝ) (x : Plane), 0 < θ → x ≠ 0 →
      ‖iteratedFDeriv ℝ n (yukawa θ) x‖ ≤ C / ‖x‖ ^ n * Real.exp (-(√θ * ‖x‖ / 2)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨C, hC, hb⟩ := exists_iteratedFDeriv_heat_le n
  obtain ⟨A, hA, h⟩ := exists_integral_power_le (p := 1 + (n : ℝ) / 2) (by linarith)
  refine ⟨C * A, by positivity, fun θ x hθ hx => ?_⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨h1, h2⟩ := h θ ‖x‖ hθ hx0
  rw [(iteratedFDeriv_yukawa hθ n hx).2]
  refine (norm_integral_le_of_norm_le (h1.const_mul C) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm, ← mul_assoc C]
    exact mul_le_mul_of_nonneg_left (hb t x ht) (Real.exp_pos _).le
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h2 hC.le).trans_eq ?_
    rw [show 2 - 2 * (1 + (n : ℝ) / 2) = -(n : ℝ) by ring, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
    ring

end Kernels

theorem Bg.YukawaDeriv.proof : Bg.YukawaDeriv.Stmt :=
  ⟨fun _ hθ => Kernels.contDiffOn_yukawa hθ, ⟨_, fun _ _ hθ hx => Kernels.yukawa_le hθ hx⟩,
    fun _ hn => let ⟨C, _, h⟩ := Kernels.exists_iteratedFDeriv_yukawa_le hn; ⟨C, h⟩⟩

end PlanarDrift
