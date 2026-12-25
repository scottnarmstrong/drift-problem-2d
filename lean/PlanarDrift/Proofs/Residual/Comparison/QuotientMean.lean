module

public import PlanarDrift.Proofs.Residual.Comparison.Matched
public import PlanarDrift.Statements.Elliptic.Harmonic

/-! Target `Residual.QuotientMean`: the second bound of Lemma 11.5 (i), §11.3, proof
§11.3. The function `χ - 1` is close to a solution of `ā_s Δv = θ v`, by Proposition 6.9, and the
mean value formula `Residual.MeanValue` holds for `v`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Comparison

lemma isTestAt_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {l : ℝ}
    {φ : Plane → F} (h : IsTestAt l 0 φ) (y : Plane) : IsTestAt l y fun u => φ (u - y) := by
  refine ⟨h.contDiff.comp (contDiff_id.sub contDiff_const), fun x hx => ?_, fun j hj x => ?_⟩
  · have h1 : tsupport (fun u => φ (u - y)) ⊆ (fun u => u - y) ⁻¹' tsupport φ :=
      closure_minimal (fun u hu => subset_tsupport φ hu)
        ((isClosed_tsupport φ).preimage (by fun_prop))
    simpa [dist_eq_norm] using h.support (h1 hx)
  · rw [iteratedFDeriv_comp_sub]
    exact h.bound j hj _

lemma ball_subset_square (y : Plane) : Metric.ball y 1 ⊆ openSquare y 2 := fun x hx i => by
  rw [mem_ball_iff_norm] at hx
  have := PiLp.norm_apply_le (x - y) i
  rw [PiLp.sub_apply, Real.norm_eq_abs] at this
  linarith

/-- A function which is close to one with the mean value formula. -/
lemma mean_error {y : Plane} {f h Φ : Plane → ℝ} {S : ℝ} (hf : ContinuousOn f (Metric.ball y 1))
    (hh : ContinuousOn h (Metric.ball y 1)) (hS : ∀ u ∈ Metric.ball y 1, |f u - h u| ≤ S)
    (hΦ0 : ∀ u, 0 ≤ Φ u) (hΦ : Continuous Φ) (hs : tsupport Φ ⊆ Metric.ball y 1)
    (hΦ1 : ∫ u, Φ u ≤ 1) (hm : h y = ∫ u, h u * Φ u) : |f y - ∫ u, f u * Φ u| ≤ 2 * S := by
  have hc : IsCompact (tsupport Φ) :=
    (isCompact_closedBall y 1).of_isClosed_subset (isClosed_tsupport _)
      (hs.trans Metric.ball_subset_closedBall)
  have hy : y ∈ Metric.ball y 1 := Metric.mem_ball_self one_pos
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS y hy)
  have int : ∀ g : Plane → ℝ, ContinuousOn g (Metric.ball y 1) → Integrable fun u => g u * Φ u :=
    fun g hg => (integrableOn_iff_integrable_of_support_subset fun u hu =>
      subset_tsupport Φ (right_ne_zero_of_mul hu)).1
        (((hg.mono hs).mul hΦ.continuousOn).integrableOn_compact hc)
  have iΦ : Integrable Φ := hΦ.integrable_of_hasCompactSupport hc
  have e : f y - ∫ u, f u * Φ u = (f y - h y) - ∫ u, (f u - h u) * Φ u := by
    have : ∫ u, (f u - h u) * Φ u = (∫ u, f u * Φ u) - h y := by
      rw [hm, ← integral_sub (int f hf) (int h hh)]
      refine integral_congr_ae (.of_forall fun u => ?_)
      simp only
      ring
    rw [this]; ring
  have b : |∫ u, (f u - h u) * Φ u| ≤ S := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc _ ≤ ∫ u, S * Φ u := by
          refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (iΦ.const_mul S)
            (.of_forall fun u => ?_)
          simp only
          rw [abs_mul, abs_of_nonneg (hΦ0 u)]
          by_cases hu : u ∈ tsupport Φ
          · exact mul_le_mul_of_nonneg_right (hS u (hs hu)) (hΦ0 u)
          · rw [image_eq_zero_of_notMem_tsupport hu, mul_zero, mul_zero]
      _ = S * ∫ u, Φ u := integral_const_mul _ _
      _ ≤ S := mul_le_of_le_one_right hS0 hΦ1
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith [hS y hy]

theorem _root_.PlanarDrift.Residual.QuotientMean.proof_of (hA : Gauge.Affine.Stmt)
    (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) (hV : Gauge.Divergence.Stmt)
    (hC : Gauge.Current.Stmt) (hE : CG.Affine.Stmt) (hT : TK.Ratio.Stmt)
    (hH : TK.Harmonic.Stmt) (hMV : Residual.MeanValue.Stmt) : Residual.QuotientMean.Stmt := by
  have H : Gauges := ⟨hA, hD, hR, hV, hC⟩
  obtain ⟨Cₑ, hCₑ, h1⟩ := exists_ready H hE hT
  obtain ⟨C, hC, h2⟩ := hH
  obtain ⟨Cm, c, hCm, hc, h3⟩ := hMV
  refine ⟨Cₑ⁻¹, max Cm (2 * C * Cₑ), c, by positivity, by positivity, hc,
    fun μ Q η P N δ s r X b d h hδ₁ y M hy hM hM' => ?_⟩
  obtain ⟨p, hp⟩ := exists_gradient H h
  have hR := h1 μ Q η P N δ s r X b d h y p hy (hp y 3)
  obtain ⟨hθ0, hθ1⟩ := theta_mem h
  obtain ⟨hs, hr⟩ := setting_pos h
  have hδ := h.delta_pos.le
  have hE1 : Cₑ * δ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hδ₁ (by linarith : 0 ≤ Cₑ)
    rwa [mul_inv_cancel₀ (by linarith)] at this
  set θ := (s / r) ^ 2 with hθ
  set a := runningDiffusivity μ η s with ha
  have ha0 : 0 < a := by linarith [h.diffusivity.1]
  have ht0 : 0 ≤ 1 - θ := by linarith
  obtain ⟨v, v1, v2, -, v3⟩ := h2 y 1 a (Cₑ * δ) _ _ _ one_pos (by positivity) hE1
    (by simpa only [mul_one] using hR.coeff) h.diffusivity
    (by simpa only [mul_one] using hR.excess_le)
    (by simpa only [mul_one, ENNReal.ofReal_one, one_mul] using hR.residual_le)
    (1 - θ) θ (-θ) (by rw [abs_of_nonneg ht0]; linarith)
    (by rw [abs_of_pos hθ0]; linarith) (by linarith)
    (by rw [abs_neg, abs_of_pos hθ0]; norm_num; linarith)
    _ _ p M (Cₑ * ((1 - θ) * δ)) hM (by positivity)
    (by simpa only [mul_one] using hR.gradient)
    (by simpa only [mul_one] using hR.equation) (by simpa only [mul_one] using hM')
    (by simpa only [mul_one, ENNReal.ofReal_one, one_mul] using hR.source_le)
  simp only [mul_one] at v1 v2 v3
  set S := C * (Cₑ * δ * M + Cₑ * ((1 - θ) * δ)) with hS
  have hS0 : 0 ≤ S := by positivity
  have hsup : ∀ u ∈ openSquare y 2, |(densityQuotient η b d r s X u - 1) - v u| ≤ S :=
    Norms.abs_le_of_avgNorm_top (by norm_num) hS0
      (((continuous_quotient H h).sub continuous_const).continuousOn.sub v1.continuousOn)
      ((le_add_right (le_add_right le_rfl)).trans v3)
  have hκ : θ / a ∈ Icc (0 : ℝ) 2 := by
    refine ⟨by positivity, (div_le_iff₀ ha0).2 ?_⟩
    linarith [h.diffusivity.1]
  obtain ⟨Φ, f0, f1, f2, f3, f4⟩ := h3 (θ / a) hκ
  have hb := ball_subset_square y
  have hsm : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    have := contDiff_const (c := Cm).mul f1.contDiff
    have e : (fun u => Cm * (Cm⁻¹ * Φ u)) = Φ := funext fun u => mul_inv_cancel_left₀ hCm.ne' _
    rwa [e] at this
  have hT1 := isTestAt_translate f1 y
  have h2le : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hmean := f4 y v ((v1.mono hb).of_le h2le) fun u hu => by
    have := v2 u (hb hu)
    field_simp
    linarith
  have hsupp : tsupport (fun u => Φ (u - y)) ⊆ Metric.ball y 1 := by
    refine subset_trans (closure_mono fun u hu => ?_) hT1.support
    exact mul_ne_zero (inv_ne_zero hCm.ne') hu
  have hint : ∫ u, Φ (u - y) = ∫ u, Φ u := integral_sub_right_eq_self Φ y
  refine ⟨fun u => Φ (u - y), fun u => f0 _, ?_, hint.trans_le f2, fun hsr => ?_, ?_⟩
  · refine ⟨contDiff_const.mul (hsm.comp (contDiff_id.sub contDiff_const)), ?_, fun j hj x => ?_⟩
    · exact subset_trans (closure_mono fun u hu => right_ne_zero_of_mul hu) hsupp
    · have hC' : 0 < max Cm (2 * C * Cₑ) := lt_max_of_lt_left hCm
      have e : (fun u => (max Cm (2 * C * Cₑ))⁻¹ * Φ (u - y)) =
          ((max Cm (2 * C * Cₑ))⁻¹ * Cm) • fun u => Cm⁻¹ * Φ (u - y) := by
        funext u; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
      have h5 := hT1.bound j hj x
      rw [one_pow, one_mul] at h5 ⊢
      rw [e, iteratedFDeriv_const_smul_apply (hT1.contDiff.contDiffAt.of_le
        (by exact_mod_cast le_top)), norm_smul, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul ?_ h5 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      rw [inv_mul_le_one₀ hC']
      exact le_max_left _ _
  · refine hint.trans_le (f3 ?_)
    have : θ = 1 := by rw [hθ, hsr, div_self hs.ne', one_pow]
    rw [this, le_div_iff₀ ha0]
    linarith [h.diffusivity.2]
  · refine (mean_error (f := fun u => densityQuotient η b d r s X u - 1)
      ((continuous_quotient H h).sub continuous_const).continuousOn (v1.continuousOn.mono hb)
      (fun u hu => hsup u (hb hu)) (fun u => f0 _)
      (hsm.continuous.comp (by fun_prop)) hsupp (hint.trans_le f2) hmean).trans ?_
    calc 2 * S = 2 * C * Cₑ * (δ * (M + (1 - θ))) := by rw [hS]; ring
      _ ≤ max Cm (2 * C * Cₑ) * (δ * (M + (1 - θ))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring

end PlanarDrift.Comparison
