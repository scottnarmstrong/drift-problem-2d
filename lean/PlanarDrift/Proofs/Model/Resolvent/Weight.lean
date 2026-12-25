module

public import PlanarDrift.Proofs.Model.Resolvent.Green
import PlanarDrift.Proofs.Model.Gauge.Weights
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! Exponential weights for the kernel without a drift and for the first series at the length one,
§5.1 and §5.1. Used for `Resolvent.Kernel` and `Resolvent.Solves`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Res

variable {η Λ : ℝ} {b : Plane → Plane}

theorem integrable_norm_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Integrable fun v : Plane => ‖v‖ * Real.exp (-(c * ‖v‖)) := by
  have h := Kernels.integrable_norm_rpow_mul_exp (a := -1) (by norm_num) hc
  simpa using h

theorem integral_exp_neg_scale {s c : ℝ} (hs : 0 < s) :
    ∫ v : Plane, Real.exp (-(c * (s * ‖v‖))) = (s ^ 2)⁻¹ * ∫ v : Plane, Real.exp (-(c * ‖v‖)) := by
  have h := Measure.integral_comp_smul (volume : Measure Plane)
    (fun v : Plane => Real.exp (-(c * ‖v‖))) s
  simp only [norm_smul, Real.norm_of_nonneg hs.le, finrank_euclideanSpace, Fintype.card_fin,
    smul_eq_mul] at h
  rw [h, abs_of_nonneg (by positivity)]

theorem exp_le_one_add {t : ℝ} : Real.exp t ≤ 1 + t * Real.exp t := by
  have h := Real.add_one_le_exp (-t)
  have h1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos t]

theorem exists_gradient_le : ∃ C : ℝ, 0 < C ∧ ∀ (Λ : ℝ) (v : Plane), 0 < Λ → v ≠ 0 →
    ‖∇ (yukawa Λ) v‖ ≤ C / ‖v‖ * Real.exp (-(√Λ * ‖v‖ / 2)) := by
  obtain ⟨C, hC, h⟩ := Kernels.exists_iteratedFDeriv_yukawa_le (n := 1) le_rfl
  refine ⟨C, hC, fun Λ v hΛ hv => ?_⟩
  rw [Basic.norm_gradient_eq_iteratedFDeriv]
  simpa using h Λ v hΛ hv

/-- The mass of `∇A` with an exponential weight. -/
theorem exists_grad_weight : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 8 ∧ ∀ (Λ c : ℝ), 0 < Λ → 0 ≤ c →
    c ≤ c₀ * √Λ → Integrable (fun v => ‖∇ (yukawa Λ) v‖ * Real.exp (c * ‖v‖)) ∧
      ∫ v, ‖∇ (yukawa Λ) v‖ * Real.exp (c * ‖v‖) ≤ 2 / √Λ := by
  obtain ⟨C, hC, hg⟩ := exists_gradient_le
  set E := ∫ v : Plane, Real.exp (-(1 / 4 * ‖v‖)) with hE
  have hE0 : 0 ≤ E := integral_nonneg fun _ => (Real.exp_pos _).le
  have hπ : 0 < 2 - Real.pi / 2 := by linarith [pi_div_eight_lt]
  refine ⟨min (1 / 8) ((2 - Real.pi / 2) / (C * E + 1)), by positivity, min_le_left _ _,
    fun Λ c hΛ hc hc0 => ?_⟩
  have hs : 0 < √Λ := Real.sqrt_pos.2 hΛ
  have h1 : c ≤ 1 / 8 * √Λ := hc0.trans (by gcongr; exact min_le_left _ _)
  have h2 : c * (C * E) ≤ (2 - Real.pi / 2) * √Λ := by
    have h3 : c ≤ (2 - Real.pi / 2) / (C * E + 1) * √Λ :=
      hc0.trans (by gcongr; exact min_le_right _ _)
    have h4 : 0 ≤ C * E := by positivity
    calc c * (C * E) ≤ c * (C * E + 1) := by gcongr; linarith
      _ ≤ (2 - Real.pi / 2) / (C * E + 1) * √Λ * (C * E + 1) := by gcongr
      _ = _ := by field_simp
  have hi1 := (Kernels.integrable_gradient_yukawa hΛ).norm
  have hi2 : Integrable fun v : Plane => c * C * Real.exp (-(1 / 4 * (√Λ * ‖v‖))) := by
    have := (GaugeLemmas.integrable_exp (a := 1 / 4 * √Λ) (by positivity)).const_mul (c * C)
    simpa only [mul_assoc] using this
  have hb : ∀ᵐ v : Plane, ‖∇ (yukawa Λ) v‖ * Real.exp (c * ‖v‖) ≤
      ‖∇ (yukawa Λ) v‖ + c * C * Real.exp (-(1 / 4 * (√Λ * ‖v‖))) := by
    filter_upwards [Kernels.ae_ne_zero] with v hv
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    calc _ ≤ ‖∇ (yukawa Λ) v‖ * (1 + c * ‖v‖ * Real.exp (c * ‖v‖)) := by
          gcongr; exact exp_le_one_add
      _ = ‖∇ (yukawa Λ) v‖ + ‖∇ (yukawa Λ) v‖ * (c * ‖v‖ * Real.exp (c * ‖v‖)) := by ring
      _ ≤ ‖∇ (yukawa Λ) v‖ + (C / ‖v‖ * Real.exp (-(√Λ * ‖v‖ / 2))) *
          (c * ‖v‖ * Real.exp (1 / 8 * √Λ * ‖v‖)) := by
          gcongr
          exact hg Λ v hΛ hv
      _ = ‖∇ (yukawa Λ) v‖ + c * C *
          (Real.exp (-(√Λ * ‖v‖ / 2)) * Real.exp (1 / 8 * √Λ * ‖v‖)) := by field_simp
      _ ≤ _ := by
          rw [← Real.exp_add]
          gcongr
          nlinarith [mul_pos hs hv']
  have hm : AEStronglyMeasurable (fun v : Plane => ‖∇ (yukawa Λ) v‖ * Real.exp (c * ‖v‖))
      volume := ((measurable_gradient_yukawa Λ).norm.mul (by fun_prop)).aestronglyMeasurable
  have hi : Integrable fun v => ‖∇ (yukawa Λ) v‖ * Real.exp (c * ‖v‖) :=
    (hi1.add hi2).mono' hm (hb.mono fun v hv => by
      rwa [Real.norm_of_nonneg (by positivity)])
  refine ⟨hi, (integral_mono_ae hi (hi1.add hi2) hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi1 hi2, integral_const_mul, integral_exp_neg_scale hs]
  have h5 := Kernels.integral_norm_gradient_yukawa_le hΛ
  have h6 : c * C * ((√Λ ^ 2)⁻¹ * E) ≤ (2 - Real.pi / 2) / √Λ := by
    calc c * C * ((√Λ ^ 2)⁻¹ * E) = c * (C * E) * (√Λ ^ 2)⁻¹ := by ring
      _ ≤ (2 - Real.pi / 2) * √Λ * (√Λ ^ 2)⁻¹ := by gcongr
      _ = _ := by field_simp
  calc _ ≤ Real.pi / 2 / √Λ + (2 - Real.pi / 2) / √Λ := add_le_add h5 h6
    _ = _ := by ring

/-- The size of the logarithmic singularity. -/
@[expose] noncomputable def logSize (v : Plane) : ℝ := 1 + Real.posLog ‖v‖⁻¹

theorem one_le_logSize (v : Plane) : 1 ≤ logSize v := by
  have := Real.posLog_nonneg (x := ‖v‖⁻¹)
  unfold logSize; linarith

theorem measurable_logSize : Measurable logSize := by
  unfold logSize
  exact measurable_const.add (Real.continuous_posLog.measurable.comp measurable_norm.inv)

theorem logSize_mul_norm_le (v : Plane) : logSize v * ‖v‖ ≤ ‖v‖ + 1 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h := Real.posLog_le_abs ‖v‖⁻¹
  rw [abs_of_pos (inv_pos.2 hv')] at h
  calc logSize v * ‖v‖ ≤ (1 + ‖v‖⁻¹) * ‖v‖ := by unfold logSize; gcongr
    _ = _ := by field_simp

/-- Powers of the logarithm are integrable with an exponential weight. -/
theorem lintegral_logSize_rpow_lt_top {c C p : ℝ} (hc : 0 < c) (hp : 1 ≤ p) (hp4 : p ≤ 4) :
    ∫⁻ v, ENNReal.ofReal (C * logSize v * Real.exp (-(c * ‖v‖))) ^ p < ∞ := by
  have e : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hm : AEStronglyMeasurable (fun v => C * logSize v * Real.exp (-(c * ‖v‖))) volume :=
    ((measurable_logSize.const_mul C).mul (by fun_prop)).aestronglyMeasurable
  have hp0 : ENNReal.ofReal p ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero]; linarith
  -- `1 + log⁺ (1/s) ≤ C s^{-1/4} e^{cs/2}`
  have key : ∀ v : Plane, v ≠ 0 → logSize v ≤
      (5 + (c / 2)⁻¹) * ‖v‖ ^ (-(1 / 4) : ℝ) * Real.exp (c / 2 * ‖v‖) := by
    intro v hv
    have hs : 0 < ‖v‖ := norm_pos_iff.2 hv
    set s := ‖v‖
    have hq : 0 < s ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos hs _
    have h1 : Real.posLog s⁻¹ ≤ 4 * s ^ (-(1 / 4) : ℝ) := by
      have h2 := Real.posLog_rpow (x := s⁻¹) (α := 1 / 4) (by
        have := inv_pos.2 hs; linarith) (by norm_num)
      have h3 := Real.posLog_le_abs (s⁻¹ ^ (1 / 4 : ℝ))
      rw [abs_of_nonneg (by positivity), h2, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le] at h3
      linarith
    have h4 : 1 ≤ Real.exp (c / 2 * s) := Real.one_le_exp (by positivity)
    have h5 : s ≤ (c / 2)⁻¹ * Real.exp (c / 2 * s) := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [Real.add_one_le_exp (c / 2 * s)]
    have h6 : s ^ (1 / 4 : ℝ) ≤ 1 + s := by
      calc s ^ (1 / 4 : ℝ) ≤ (1 + s) ^ (1 / 4 : ℝ) := by gcongr; linarith
        _ ≤ (1 + s) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 1 + s := Real.rpow_one _
    have h7 : s ^ (-(1 / 4) : ℝ) * s ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hs]; norm_num
    have h8 : 1 ≤ s ^ (-(1 / 4) : ℝ) * ((1 + (c / 2)⁻¹) * Real.exp (c / 2 * s)) := by
      calc (1 : ℝ) = s ^ (-(1 / 4) : ℝ) * s ^ (1 / 4 : ℝ) := h7.symm
        _ ≤ _ := by
          gcongr
          calc s ^ (1 / 4 : ℝ) ≤ 1 + s := h6
            _ ≤ Real.exp (c / 2 * s) + (c / 2)⁻¹ * Real.exp (c / 2 * s) := add_le_add h4 h5
            _ = (1 + (c / 2)⁻¹) * Real.exp (c / 2 * s) := by ring
    calc logSize v ≤ s ^ (-(1 / 4) : ℝ) * ((1 + (c / 2)⁻¹) * Real.exp (c / 2 * s)) +
          4 * s ^ (-(1 / 4) : ℝ) * Real.exp (c / 2 * s) := by
          unfold logSize
          exact add_le_add h8 (h1.trans (le_mul_of_one_le_right (by positivity) h4))
      _ = _ := by ring
  have hL : MemLp (fun v => C * logSize v * Real.exp (-(c * ‖v‖))) (ENNReal.ofReal p) volume := by
    refine Kernels.memLp_of_le_radial (C := |C| * (5 + (c / 2)⁻¹)) (a := 1 / 4) (c := c / 2) hm
      (by positivity) hp0 ENNReal.ofReal_ne_top (by rw [e]; linarith) ?_
    filter_upwards [Kernels.ae_ne_zero] with v hv
    have h0 : 0 ≤ logSize v := zero_le_one.trans (one_le_logSize v)
    rw [norm_mul, norm_mul, Real.norm_eq_abs C, Real.norm_of_nonneg h0,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ |C| * ((5 + (c / 2)⁻¹) * ‖v‖ ^ (-(1 / 4) : ℝ) * Real.exp (c / 2 * ‖v‖)) *
          Real.exp (-(c * ‖v‖)) := by gcongr; exact key v hv
      _ = |C| * (5 + (c / 2)⁻¹) * (‖v‖ ^ (-(1 / 4) : ℝ) *
          (Real.exp (c / 2 * ‖v‖) * Real.exp (-(c * ‖v‖)))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 3; ring
  have := hL.eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 ENNReal.ofReal_ne_top hm, e] at this
  refine lt_of_le_of_lt (lintegral_mono fun v => ?_) this
  have hp' : 0 ≤ p := by linarith
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

end PlanarDrift.Res
