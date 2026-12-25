module

public import PlanarDrift.Proofs.Density.TileSums.Basic
public import PlanarDrift.Statements.Good.Ratios

/-! The weights `ψ_s(· - a)` as probability measures, and the bounds of `Γ_a(w)` (§9.2)
by `log w` on a disk. `Good.RingDensity.Stmt` is a hypothesis. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift.DensTiles

/-- The measure `ψ_s(x - a) dx`. -/
@[expose]
noncomputable def ringMeasure (s : ℝ) (a : Plane) : Measure Plane :=
  volume.withDensity fun x => ENNReal.ofReal (ringDensity s (x - a))

variable (hG : Good.RingDensity.Stmt) {s : ℝ}
include hG

lemma continuous_ring (hs : 0 < s) : Continuous (ringDensity s) := (hG s hs).1.contDiff.continuous

lemma measurable_ring (hs : 0 < s) (a : Plane) :
    Measurable fun x => ENNReal.ofReal (ringDensity s (x - a)) :=
  ((continuous_ring hG hs).measurable.comp (measurable_sub_const a)).ennreal_ofReal

lemma dist_lt_of_ring_ne_zero (hs : 0 < s) {x a : Plane} (h : ringDensity s (x - a) ≠ 0) :
    dist x a < s := by
  have h1 := (hG s hs).1.support (subset_tsupport _ h)
  simpa [dist_eq_norm] using h1.2

lemma integrable_ring (hs : 0 < s) (a : Plane) : Integrable fun x => ringDensity s (x - a) :=
  ((continuous_ring hG hs).integrable_of_hasCompactSupport (hG s hs).1.compact).comp_sub_right a

lemma isProbabilityMeasure_ringMeasure (hs : 0 < s) (a : Plane) :
    IsProbabilityMeasure (ringMeasure s a) := by
  constructor
  rw [ringMeasure, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_ring hG hs a)
      (.of_forall fun x => (hG s hs).2.1 _), integral_sub_right_eq_self, (hG s hs).2.2.2.1,
    ENNReal.ofReal_one]

lemma ae_ringMeasure (hs : 0 < s) (a : Plane) : ∀ᵐ x ∂ringMeasure s a, x ∈ ball a s := by
  rw [ringMeasure, ae_withDensity_iff (measurable_ring hG hs a)]
  refine .of_forall fun x hx => dist_lt_of_ring_ne_zero hG hs fun h => hx ?_
  rw [h, ENNReal.ofReal_zero]

lemma integral_ringMeasure (hs : 0 < s) (a : Plane) (g : Plane → ℝ) :
    ∫ x, g x ∂ringMeasure s a = ∫ x, ringDensity s (x - a) * g x := by
  rw [ringMeasure, integral_withDensity_eq_integral_toReal_smul (measurable_ring hG hs a)
    (.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal ((hG s hs).2.1 _), smul_eq_mul]

/-- A function which is continuous in the closed disk is integrable. -/
lemma integrable_ringMeasure (hs : 0 < s) (a : Plane) {g : Plane → ℝ}
    (hg : ContinuousOn g (closedBall a s)) : Integrable g (ringMeasure s a) := by
  have := isProbabilityMeasure_ringMeasure hG hs a
  have h1 := hg.integrableOn_compact (μ := ringMeasure s a) (isCompact_closedBall a s)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
    ((ae_ringMeasure hG hs a).mono fun x hx => ball_subset_closedBall hx)] at h1

/-- Bounds of `Γ_a(w)`: `exp |Γ_a(w)|` is at most the average of `exp |log w - M_h(a; w)|`. -/
lemma exp_abs_logGap_le {h : ℝ} (hh : 0 < h) (a : Plane) {w : Plane → ℝ}
    (hw : ContinuousOn w (closedBall a h)) (h0 : ∀ x ∈ closedBall a h, 0 < w x) :
    ENNReal.ofReal (Real.exp |logGap h a w|) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp |Real.log (w x) - logMean h a w|) ∂ringMeasure h a := by
  have := isProbabilityMeasure_ringMeasure hG hh a
  set κ := ringMeasure h a
  obtain ⟨M, hM⟩ : ∃ M, M = logMean h a w := ⟨_, rfl⟩
  have hae : ∀ᵐ x ∂κ, x ∈ closedBall a h :=
    (ae_ringMeasure hG hh a).mono fun x hx => ball_subset_closedBall hx
  have hlog : ContinuousOn (fun x => Real.log (w x) - M) (closedBall a h) :=
    (continuousOn_log hw h0).sub continuousOn_const
  have hE : Integrable (fun x => Real.exp |Real.log (w x) - M|) κ :=
    integrable_ringMeasure hG hh a (Real.continuous_exp.comp_continuousOn hlog.abs)
  have hu : Integrable (fun x => Real.exp (Real.log (w x) - M)) κ :=
    integrable_ringMeasure hG hh a (Real.continuous_exp.comp_continuousOn hlog)
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ x, Real.exp (Real.log (w x) - M) ∂κ := ⟨_, rfl⟩
  have hI0 : 0 < I := by
    rw [hI, integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) hu]
    have : Function.support (fun x => Real.exp (Real.log (w x) - M)) = univ := by
      ext x; simp [Real.exp_ne_zero]
    rw [this, measure_univ]
    exact one_pos
  have hgap : logGap h a w = Real.log I := by
    have h1 : ∫ x, ringDensity h (x - a) * w x = Real.exp M * I := by
      rw [← integral_ringMeasure hG hh, hI, ← integral_const_mul]
      refine integral_congr_ae (hae.mono fun x hx => ?_)
      simp only
      rw [Real.exp_sub, Real.exp_log (h0 x hx)]
      field_simp
    rw [logGap, h1, Real.log_mul (Real.exp_ne_zero _) hI0.ne', Real.log_exp, ← hM,
      add_sub_cancel_left]
  rw [← hM, ← ofReal_integral_eq_lintegral_ofReal hE (.of_forall fun x => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hgap]
  rcases abs_cases (Real.log I) with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1, Real.exp_log hI0, hI]
    exact integral_mono hu hE fun x => Real.exp_le_exp.2 (le_abs_self _)
  · rw [h1, Real.exp_neg, Real.exp_log hI0]
    have h2 : I⁻¹ = ∫ x, (2 * I - Real.exp (Real.log (w x) - M)) * (I ^ 2)⁻¹ ∂κ := by
      rw [integral_mul_const, integral_sub (integrable_const _) hu, ← hI, integral_const]
      simp only [probReal_univ, one_smul]
      field_simp
      ring
    rw [h2]
    refine integral_mono (((integrable_const _).sub hu).mul_const _) hE fun x => ?_
    simp only
    have h3 := Real.exp_pos (Real.log (w x) - M)
    refine le_trans ?_ (Real.exp_le_exp.2 (neg_le_abs _))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ h3]
    nlinarith [sq_nonneg (I - Real.exp (Real.log (w x) - M))]

end PlanarDrift.DensTiles
