module

public import PlanarDrift.Proofs.Model.Gauge.Conv
public import PlanarDrift.Proofs.Model.Gauge.Weights
import Mathlib.Analysis.Real.Pi.Bounds

/-! The kernels of `(Λ-Δ)⁻¹` with an exponential weight, for `Gauge.Local` (§5.2): the
gradient has the norm `2/√Λ` in `L¹` with a small weight, so that `η b·∇(Λ-Δ)⁻¹` is a contraction
for `Λ ≥ 16η²`, also with the weight. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.GaugeLemmas

theorem exists_grad_weight (hY : Bg.YukawaBasic.Stmt) (hD : Bg.YukawaDeriv.Stmt) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ ∀ Λ : ℝ, 0 < Λ →
      ∫⁻ v, ‖∇ (yukawa Λ) v‖ₑ * ENNReal.ofReal (Real.exp (κ * √Λ * ‖v‖)) ≤
        ENNReal.ofReal (2 / √Λ) := by
  obtain ⟨C, hC, hle⟩ := exists_yukawa_le hD
  obtain ⟨K, hK, hKp⟩ := exists_integral_profile
  set κ := min (1 / 4) (1 / (40 * (C * K))) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 4 := min_le_left _ _
  have hκ2 : κ * (C * K) ≤ 1 / 40 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / 4) (1 / (40 * (C * K))))
      (show 0 ≤ C * K by positivity)
    refine this.trans_eq ?_
    field_simp
  refine ⟨κ, hκ0, hκ1, fun Λ hΛ => ?_⟩
  have hs : 0 < √Λ := Real.sqrt_pos.2 hΛ
  obtain ⟨-, -, -, -, hi, hn, -⟩ := hY Λ hΛ
  have hpt : ∀ᵐ v : Plane, ‖∇ (yukawa Λ) v‖ₑ * ENNReal.ofReal (Real.exp (κ * √Λ * ‖v‖)) ≤
      ENNReal.ofReal (‖∇ (yukawa Λ) v‖ + κ * √Λ * C * profile (√Λ / 4) 0 v) := by
    filter_upwards [Measure.ae_ne volume 0] with v hv
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    set t := κ * √Λ * ‖v‖ with ht
    have ht0 : 0 ≤ t := by positivity
    have h1 : Real.exp t ≤ 1 + t * Real.exp t := by
      have := Real.add_one_le_exp (-t)
      have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos t]
    have h3 := (hle Λ v hΛ hv).2
    have h4 : Real.exp t ≤ Real.exp (√Λ / 4 * ‖v‖) := by
      refine Real.exp_le_exp.2 ?_
      rw [ht]
      have : κ * √Λ ≤ √Λ / 4 := by nlinarith
      gcongr
    calc _ ≤ ‖∇ (yukawa Λ) v‖ * (1 + t * Real.exp t) := by gcongr
      _ = ‖∇ (yukawa Λ) v‖ + ‖∇ (yukawa Λ) v‖ * (t * Real.exp t) := by ring
      _ ≤ ‖∇ (yukawa Λ) v‖ + C * ‖v‖⁻¹ * Real.exp (-(√Λ / 2 * ‖v‖)) *
          (t * Real.exp (√Λ / 4 * ‖v‖)) := by gcongr
      _ = _ := by
        have e : Real.exp (-(√Λ / 4 * ‖v‖)) =
            Real.exp (-(√Λ / 2 * ‖v‖)) * Real.exp (√Λ / 4 * ‖v‖) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [profile, e, ht]
        field_simp
        ring
  have hp : Integrable fun v => κ * √Λ * C * profile (√Λ / 4) 0 v :=
    (integrable_profile (by positivity) 0).const_mul _
  refine (lintegral_mono_ae hpt).trans ?_
  have hip : Integrable fun v => ‖∇ (yukawa Λ) v‖ + κ * √Λ * C * profile (√Λ / 4) 0 v :=
    hi.norm.add hp
  rw [← ofReal_integral_eq_lintegral_ofReal hip (.of_forall fun v =>
    add_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (profile_nonneg le_rfl v)))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : ∫ v, (‖∇ (yukawa Λ) v‖ + κ * √Λ * C * profile (√Λ / 4) 0 v) =
      (∫ v, ‖∇ (yukawa Λ) v‖) + κ * √Λ * C * ∫ v, profile (√Λ / 4) 0 v := by
    rw [integral_add hi.norm hp, integral_const_mul]
  refine h5.le.trans ?_
  have h6 := hKp (√Λ / 4) 0 (by positivity) le_rfl
  calc _ ≤ Real.pi / 2 / √Λ + κ * √Λ * C * (K * (((√Λ / 4) ^ 2)⁻¹ + 0 * (√Λ / 4)⁻¹)) := by gcongr
    _ = (Real.pi / 2 + 16 * (κ * (C * K))) / √Λ := by field_simp; ring
    _ ≤ _ := by
      gcongr
      linarith [Real.pi_lt_d2]

theorem exists_yukawa_weight (hD : Bg.YukawaDeriv.Stmt) : ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 0 < Λ →
    ∫⁻ v, ENNReal.ofReal (yukawa Λ v) * ENNReal.ofReal (Real.exp (1 / 4 * √Λ * ‖v‖)) ≤
      ENNReal.ofReal (C / Λ) := by
  obtain ⟨C, hC, hle⟩ := exists_yukawa_le hD
  obtain ⟨K, hK, hKp⟩ := exists_integral_profile
  refine ⟨C * K * 20, by positivity, fun Λ hΛ => ?_⟩
  have hs : 0 < √Λ := Real.sqrt_pos.2 hΛ
  have hpt : ∀ᵐ v : Plane, ENNReal.ofReal (yukawa Λ v) *
      ENNReal.ofReal (Real.exp (1 / 4 * √Λ * ‖v‖)) ≤
        ENNReal.ofReal C * ENNReal.ofReal (profile (√Λ / 4) (√Λ)⁻¹ v) := by
    filter_upwards [Measure.ae_ne volume 0] with v hv
    rw [← ENNReal.ofReal_mul' (Real.exp_nonneg _), ← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_right (hle Λ v hΛ hv).1 (Real.exp_nonneg _)).trans_eq ?_
    have e : Real.exp (-(√Λ / 4 * ‖v‖)) =
        Real.exp (-(√Λ / 2 * ‖v‖)) * Real.exp (1 / 4 * √Λ * ‖v‖) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [profile, profile, e]
    ring
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_profile (by positivity) (by positivity), ← ENNReal.ofReal_mul hC.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 := hKp (√Λ / 4) (√Λ)⁻¹ (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left h6 hC.le).trans_eq ?_
  have h7 : √Λ ^ 2 = Λ := Real.sq_sqrt hΛ.le
  rw [show C * K * 20 / Λ = C * K * 20 / √Λ ^ 2 by rw [h7]]
  field_simp
  ring

/-- The convolutions of a function which is small near `x`. -/
theorem conv_weight {κ Cy : ℝ} (hC : Bg.YukawaConv.Stmt) (hκ : κ ≤ 1 / 4)
    (h1 : ∀ Λ : ℝ, 0 < Λ → ∫⁻ v, ‖∇ (yukawa Λ) v‖ₑ * ENNReal.ofReal (Real.exp (κ * √Λ * ‖v‖)) ≤
      ENNReal.ofReal (2 / √Λ))
    (hCy : 0 < Cy) (h2 : ∀ Λ : ℝ, 0 < Λ → ∫⁻ v, ENNReal.ofReal (yukawa Λ v) *
      ENNReal.ofReal (Real.exp (1 / 4 * √Λ * ‖v‖)) ≤ ENNReal.ofReal (Cy / Λ))
    {Λ B D : ℝ} {F : Plane → ℝ} (hΛ : 0 < Λ) (hF : AEStronglyMeasurable F volume)
    (hB : ∀ᵐ x, |F x| ≤ B) (hD : 0 ≤ D) {x : Plane}
    (hx : ∀ᵐ y, |F y| ≤ D * Real.exp (κ * √Λ * ‖y - x‖)) :
    |conv Λ F x| ≤ D * (Cy / Λ) ∧ ‖∇ (conv Λ F) x‖ ≤ D * (2 / √Λ) := by
  have hs : 0 < √Λ := Real.sqrt_pos.2 hΛ
  have hy0 (v : Plane) : 0 ≤ yukawa Λ v :=
    setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => by unfold heat; positivity
  constructor
  · rw [← Real.norm_eq_abs, conv]
    refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal
      (by positivity) ?_)
    calc _ ≤ ∫⁻ y, ENNReal.ofReal D * (ENNReal.ofReal (yukawa Λ (x - y)) *
          ENNReal.ofReal (Real.exp (1 / 4 * √Λ * ‖x - y‖))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hx] with y hy
          rw [← ENNReal.ofReal_mul (hy0 _), ← ENNReal.ofReal_mul hD]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, Real.norm_of_nonneg (hy0 _), Real.norm_eq_abs, mul_left_comm]
          refine mul_le_mul_of_nonneg_left (hy.trans ?_) (hy0 _)
          rw [norm_sub_rev y x]
          gcongr
      _ = ENNReal.ofReal D * ∫⁻ v, ENNReal.ofReal (yukawa Λ v) *
          ENNReal.ofReal (Real.exp (1 / 4 * √Λ * ‖v‖)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_left_eq_self
            (fun v => ENNReal.ofReal (yukawa Λ v) * ENNReal.ofReal (Real.exp (1 / 4 * √Λ * ‖v‖)))]
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul hD]
          exact mul_le_mul_right (h2 Λ hΛ) _
  · rw [gradient_conv hC hΛ hF hB]
    refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal
      (by positivity) ?_)
    calc _ ≤ ∫⁻ y, ENNReal.ofReal D * (‖∇ (yukawa Λ) (x - y)‖ₑ *
          ENNReal.ofReal (Real.exp (κ * √Λ * ‖x - y‖))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hx] with y hy
          rw [← ofReal_norm (∇ (yukawa Λ) (x - y)), ← ENNReal.ofReal_mul (norm_nonneg _),
            ← ENNReal.ofReal_mul hD]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_smul, Real.norm_eq_abs, mul_comm |F y|, mul_left_comm]
          refine mul_le_mul_of_nonneg_left (hy.trans ?_) (norm_nonneg _)
          rw [norm_sub_rev y x]
      _ = ENNReal.ofReal D * ∫⁻ v, ‖∇ (yukawa Λ) v‖ₑ *
          ENNReal.ofReal (Real.exp (κ * √Λ * ‖v‖)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_left_eq_self
            (fun v => ‖∇ (yukawa Λ) v‖ₑ * ENNReal.ofReal (Real.exp (κ * √Λ * ‖v‖)))]
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul hD]
          exact mul_le_mul_right (h1 Λ hΛ) _

end PlanarDrift.GaugeLemmas
