module

public import PlanarDrift.Proofs.Model.Resolvent.KernelUnit
public import PlanarDrift.Proofs.Model.Resolvent.Affine

/-! Targets `Resolvent.Kernel` (§5.1) and `Resolvent.Law` (§1.4, §5.2): the bound of
the kernel at every length, by a change of units, and the exponential moments. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace Res

variable {η θ : ℝ} {b : Plane → Plane}

theorem greenDensity_le_unit {K c θ₀ : ℝ} (hK : 0 < K) (hc : 0 < c)
    (h : ∀ (η θ : ℝ) (b : Plane → Plane), IsData η θ b → θ + 16 * η ^ 2 = 1 → θ₀ ≤ θ →
      ∀ x y, x ≠ y → greenDensity η b θ x y ≤
        ENNReal.ofReal (K * logSize (x - y) * Real.exp (-(c * ‖x - y‖))))
    {r : ℝ} (hr : 0 < r) (hD : IsData η (r ^ 2)⁻¹ b) (hθ : θ₀ * (1 + 16 * (η * r) ^ 2) ≤ 1)
    {x y : Plane} (hxy : x ≠ y) : greenDensity η b (r ^ 2)⁻¹ x y ≤
      ENNReal.ofReal (K * (1 + Real.posLog (r / ‖x - y‖)) * Real.exp (-(c * ‖x - y‖ / r))) := by
  set Λ := (r ^ 2)⁻¹ + 16 * η ^ 2 with hΛ
  have hΛ0 : 0 < Λ := hD.isBase.pos
  set S := (√Λ)⁻¹ with hS
  have hS0 : 0 < S := inv_pos.2 (Real.sqrt_pos.2 hΛ0)
  have hS2 : S ^ 2 * Λ = 1 := by
    rw [hS, inv_pow, Real.sq_sqrt hΛ0.le, inv_mul_cancel₀ hΛ0.ne']
  have hSr : S ≤ r := by
    rw [← pow_le_pow_iff_left₀ hS0.le hr.le two_ne_zero]
    have h1 : S ^ 2 * (r ^ 2)⁻¹ ≤ 1 := by
      rw [← hS2]
      gcongr
      rw [hΛ]
      exact le_add_of_nonneg_right (by positivity)
    rwa [← div_eq_mul_inv, div_le_one₀ (by positivity)] at h1
  have e : ∀ x, sim 0 S (LinearIsometryEquiv.refl ℝ Plane) (S⁻¹ • x) = x := fun x => by
    simp [sim, smul_smul, mul_inv_cancel₀ hS0.ne']
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hn : ‖S⁻¹ • x - S⁻¹ • y‖ = ‖x - y‖ / S := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hη := hD.eta_nonneg
  have hD' : IsData (S * η) (S ^ 2 * (r ^ 2)⁻¹)
      (simDrift 0 S (LinearIsometryEquiv.refl ℝ Plane) b) := by
    refine ⟨by positivity, by positivity, ?_, fun x => ?_⟩
    · exact (LinearIsometryEquiv.refl ℝ Plane).symm.continuous.measurable.comp
        (hD.meas.comp (measurableEmbedding_sim hS0.ne').measurable)
    · rw [simDrift, LinearIsometryEquiv.norm_map]
      exact hD.norm_le _
  have h1 := h _ _ _ hD' (by rw [← hS2, hΛ]; ring) ?_ (S⁻¹ • x) (S⁻¹ • y)
    (fun h => hxy (smul_right_injective _ (inv_ne_zero hS0.ne') h))
  · rw [← greenDensity_sim hS0, e, e, logSize, hn] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : (‖x - y‖ / S)⁻¹ ≤ r / ‖x - y‖ := by rw [inv_div]; gcongr
    have h3 : Real.posLog (‖x - y‖ / S)⁻¹ ≤ Real.posLog (r / ‖x - y‖) :=
      Real.posLog_le_posLog (by have : 0 < (‖x - y‖ / S)⁻¹ := by positivity
                                linarith) h2
    have h4 : c * ‖x - y‖ / r ≤ c * (‖x - y‖ / S) := by rw [← mul_div_assoc]; gcongr
    have h5 := Real.posLog_nonneg (x := (‖x - y‖ / S)⁻¹)
    have h6 := Real.posLog_nonneg (x := r / ‖x - y‖)
    gcongr
  · have h2 : S ^ 2 * (r ^ 2)⁻¹ * (1 + 16 * (η * r) ^ 2) = 1 := by
      have h3 : (r ^ 2)⁻¹ * (1 + 16 * (η * r) ^ 2) = Λ := by rw [hΛ]; field_simp
      rw [mul_assoc, h3, hS2]
    have h3 : 0 < 1 + 16 * (η * r) ^ 2 := by positivity
    exact le_of_mul_le_mul_right (hθ.trans_eq h2.symm) h3

end Res

/-- `u.model.res.decay`: the bound of the kernel of `(1+r²𝓛)⁻¹`, §5.1. -/
theorem Resolvent.Kernel.proof : Resolvent.Kernel.Stmt := by
  intro A
  have h0 : 0 < 1 + 16 * A ^ 2 := by positivity
  obtain ⟨K, c, hK, hc, h⟩ := Res.exists_greenDensity_le (θ₀ := (1 + 16 * A ^ 2)⁻¹) (by positivity)
  refine ⟨K, c, hc, fun η r b hη hr hA hb hb1 => ?_⟩
  have hD : Res.IsData η (r ^ 2)⁻¹ b := ⟨hη, by positivity, hb, hb1⟩
  refine ⟨Res.measurable_greenDensity hD, fun x y hxy =>
    Res.greenDensity_le_unit hK hc h hr hD ?_ hxy⟩
  rw [inv_mul_le_iff₀ h0, mul_one]
  gcongr

namespace Res

variable {η : ℝ} {b : Plane → Plane}

theorem IsData.of_length {r : ℝ} (hη : 0 ≤ η) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) : IsData η (r ^ 2)⁻¹ b :=
  ⟨hη, by positivity, hb, hb1⟩

theorem isProbabilityMeasure_resolventLaw {r : ℝ} (hr : 0 < r) (hD : IsData η (r ^ 2)⁻¹ b)
    (x : Plane) : IsProbabilityMeasure (resolventLaw η b r x) := by
  constructor
  rw [resolventLaw, Measure.smul_apply, green_univ hD, inv_inv, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

theorem measurable_resolventLaw (r : ℝ) (hD : IsData η (r ^ 2)⁻¹ b) :
    Measurable (resolventLaw η b r) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [resolventLaw, Measure.smul_apply, smul_eq_mul]
  exact ((Measure.measurable_coe hs).comp
    (measurable_withDensity (measurable_greenDensity hD))).const_mul _

/-- Integrals of functions of the scaled distance. -/
theorem lintegral_scale {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ≥0∞) (x : Plane) :
    ∫⁻ y : Plane, f (‖x - y‖ / r) = ENNReal.ofReal (r ^ 2) * ∫⁻ v : Plane, f ‖v‖ := by
  rw [lintegral_sub_left (fun v => f (‖v‖ / r)) x,
    lintegral_sim (z := 0) (O := LinearIsometryEquiv.refl ℝ Plane) hr.ne']
  congr 1
  refine lintegral_congr fun v => ?_
  simp only [sim, LinearIsometryEquiv.coe_refl, id_eq, zero_add, norm_smul,
    Real.norm_of_nonneg hr.le]
  rw [mul_div_cancel_left₀ _ hr.ne']

end Res

/-- `u.model.res.all`: the law of the particle at the exponential time is a probability measure with
exponential moments, §1.4, §5.2. -/
theorem Resolvent.Law.proof : Resolvent.Law.Stmt := by
  intro A
  obtain ⟨K, c, hc, h⟩ := Resolvent.Kernel.proof A
  set E := ∫⁻ v : Plane, ENNReal.ofReal (|K| * Res.logSize v * Real.exp (-(c / 2 * ‖v‖))) with hE
  have hEt : E ≠ ∞ := by
    have := Res.lintegral_logSize_rpow_lt_top (C := |K|) (p := 1) (half_pos hc) le_rfl
      (by norm_num)
    simpa only [ENNReal.rpow_one] using this.ne
  refine ⟨E.toReal, c / 2, by positivity, fun η r b hη hr hA hb hb1 => ?_⟩
  have hD := Res.IsData.of_length hη hr hb hb1
  refine ⟨Res.measurable_resolventLaw r hD, fun x =>
    ⟨Res.isProbabilityMeasure_resolventLaw hr hD x, ?_⟩⟩
  obtain ⟨hm, hle⟩ := h η r b hη hr hA hb hb1
  have hw : Measurable fun y : Plane => ENNReal.ofReal (Real.exp (c / 2 * ‖y - x‖ / r)) := by
    fun_prop
  rw [resolventLaw, green, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (Res.measurable_right hm x) hw,
    ENNReal.ofReal_toReal hEt, smul_eq_mul]
  set f : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (|K| * (1 + Real.posLog s⁻¹) * Real.exp (-(c / 2 * s))) with hf
  have h1 : ∀ᵐ y, (greenDensity η b (r ^ 2)⁻¹ x * fun y => ENNReal.ofReal
      (Real.exp (c / 2 * ‖y - x‖ / r))) y ≤ f (‖x - y‖ / r) := by
    have hne : ∀ᵐ y, y ≠ x := by simp [ae_iff]
    filter_upwards [hne] with y hy
    refine (mul_le_mul_left (hle x y hy.symm) _).trans ?_
    have h2 := Real.posLog_nonneg (x := r / ‖x - y‖)
    rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_assoc, ← Real.exp_add, hf]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_div, norm_sub_rev y x]
    gcongr
    · exact le_abs_self K
    · exact le_of_eq (by ring)
  calc _ ≤ ENNReal.ofReal (r ^ 2)⁻¹ * ∫⁻ y, f (‖x - y‖ / r) := by
        gcongr 1
        exact lintegral_mono_ae h1
    _ = _ := by
        rw [Res.lintegral_scale hr, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
        rfl

end PlanarDrift
