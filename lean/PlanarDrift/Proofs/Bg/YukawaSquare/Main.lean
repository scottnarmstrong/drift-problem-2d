module

public import PlanarDrift.Statements.Bg.YukawaSquare
import PlanarDrift.Proofs.Bg.Kernels.YukawaMass

/-! `Bg.YukawaSquare` (§7.10): the convolution of the kernel of `(θ-Δ)⁻¹` with itself near the
origin. By the semigroup property of the heat kernel it is `(4π)⁻¹ ∫₀^∞ e^{-θt} e^{-|z|²/4t} dt`.
The difference from the value at `0` is an integral of `1 - e^{-|z|²/4t}`, which is at most one
for `t < |z|²` and at most `|z|²/(2t) e^{-|z|²/8t}` for `t ≥ |z|²`. -/

public section

open MeasureTheory Set

namespace PlanarDrift

namespace YukawaSquare

/-- The convolution as an integral over one time. -/
theorem convolution_eq {θ : ℝ} (hθ : 0 < θ) (z : Plane) :
    ∫ y, yukawa θ (z - y) * yukawa θ y =
      (4 * Real.pi)⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) *
        Real.exp (-(‖z‖ ^ 2 / (4 * t))) := by
  rw [Kernels.integral_yukawa_mul_yukawa hθ hθ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
  have e (t : ℝ) : Real.exp (-(θ * (u - t))) * Real.exp (-(θ * t)) = Real.exp (-(θ * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [e, setIntegral_const, heat]
  simp only [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hu.le, smul_eq_mul]
  field_simp

/-- The integrand of the difference, for short and for long times. -/
theorem one_sub_exp_le {r t : ℝ} (ht : 0 < t) :
    1 - Real.exp (-(r ^ 2 / (4 * t))) ≤ (Iio (r ^ 2)).indicator 1 t +
      r ^ 2 / 2 * (t⁻¹ * Real.exp (-(r ^ 2 / (8 * t)))) := by
  by_cases h : t < r ^ 2
  · rw [indicator_of_mem (mem_Iio.2 h), Pi.one_apply]
    have : 0 ≤ r ^ 2 / 2 * (t⁻¹ * Real.exp (-(r ^ 2 / (8 * t)))) := by positivity
    linarith [Real.exp_pos (-(r ^ 2 / (4 * t)))]
  · rw [indicator_of_notMem (by simpa using h), zero_add]
    have h1 := Real.add_one_le_exp (-(r ^ 2 / (4 * t)))
    have h2 := Real.add_one_le_exp (-(r ^ 2 / (8 * t)))
    have h3 : r ^ 2 / (8 * t) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith [not_lt.1 h]
    calc _ ≤ r ^ 2 / (2 * t) * (1 / 2) := by
          rw [show r ^ 2 / (2 * t) * (1 / 2) = r ^ 2 / (4 * t) by ring]; linarith
      _ ≤ r ^ 2 / (2 * t) * Real.exp (-(r ^ 2 / (8 * t))) := by gcongr; linarith
      _ = _ := by field_simp

/-- The bound for the time integral. -/
theorem abs_integral_sub_le {θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r) :
    |(∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) * Real.exp (-(r ^ 2 / (4 * t)))) - θ⁻¹| ≤
      15 * r ^ 2 * (1 + Real.posLog (√θ * r)⁻¹) := by
  obtain ⟨i1, h1⟩ := Kernels.integral_log_le hθ hr
  have hL := Real.posLog_nonneg (x := (√θ * r)⁻¹)
  have i0 := Kernels.integrableOn_exp_neg_mul_Ioi hθ
  have i2 : IntegrableOn (fun t : ℝ => Real.exp (-(θ * t)) * Real.exp (-(r ^ 2 / (4 * t))))
      (Ioi 0) := by
    refine i0.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by
      have : 0 ≤ r ^ 2 / (4 * t) := by positivity
      linarith))
  have i3 : IntegrableOn ((Iio (r ^ 2)).indicator (1 : ℝ → ℝ)) (Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Iio, Iio_inter_Ioi]
    exact integrableOn_const (by simp)
  have e3 : ∫ t in Ioi (0 : ℝ), (Iio (r ^ 2)).indicator (1 : ℝ → ℝ) t = r ^ 2 := by
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
    simp [sq_nonneg]
  rw [← Kernels.integral_exp_neg_mul_Ioi hθ, abs_sub_comm, ← integral_sub i0 i2, abs_of_nonneg]
  · calc _ ≤ ∫ t in Ioi (0 : ℝ), ((Iio (r ^ 2)).indicator (1 : ℝ → ℝ) t + r ^ 2 / 2 *
          (Real.exp (-(θ * t)) * (t⁻¹ * Real.exp (-(r ^ 2 / (8 * t)))))) := by
          refine setIntegral_mono_on (i0.sub i2) (i3.add (i1.const_mul _)) measurableSet_Ioi
            fun t (ht : 0 < t) => ?_
          have h2 := one_sub_exp_le (r := r) ht
          have h3 : Real.exp (-(θ * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
            have : 0 ≤ θ * t := by positivity
            linarith)
          have h4 : (0 : ℝ) ≤ (Iio (r ^ 2)).indicator 1 t :=
            indicator_nonneg (fun _ _ => zero_le_one) _
          have h5 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(θ * t))).le
          have h6 := mul_le_mul_of_nonneg_right h3 h4
          linarith
      _ ≤ r ^ 2 + r ^ 2 / 2 * (28 * (1 + Real.posLog (√θ * r)⁻¹) * 1) := by
          rw [integral_add i3 (i1.const_mul _), e3, integral_const_mul]
          gcongr
          refine h1.trans ?_
          gcongr
          exact Real.exp_le_one_iff.2 (by
            have : 0 ≤ √θ * r / 2 := by positivity
            linarith)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg r) hL]
  · refine setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [← mul_one_sub]
    refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_))
    have : 0 ≤ r ^ 2 / (4 * t) := by positivity
    linarith

end YukawaSquare

theorem Bg.YukawaSquare.proof : Bg.YukawaSquare.Stmt := by
  refine ⟨(4 * Real.pi)⁻¹ * 15, fun θ z hθ =>
    ⟨Kernels.integrable_yukawa_mul_yukawa hθ hθ z, ?_⟩⟩
  have hp := Real.pi_pos
  rcases eq_or_ne z 0 with rfl | hz
  · have h := Kernels.integral_yukawa_sq hθ
    simp only [zero_sub, Kernels.yukawa_neg, ← pow_two, h]
    simp
  · rw [YukawaSquare.convolution_eq hθ, mul_inv (4 * Real.pi), ← mul_sub, abs_mul,
      abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (YukawaSquare.abs_integral_sub_le hθ (norm_pos_iff.2 hz))
      (by positivity)).trans_eq (by ring)

end PlanarDrift
