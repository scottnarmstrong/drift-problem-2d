module

public import PlanarDrift.Statements.Sharp.TestLeading
public import PlanarDrift.Proofs.Residual.LeadingB.Op
public import PlanarDrift.Proofs.Model.Resolvent.Green
public import PlanarDrift.Proofs.Model.SetupSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Proof of `Sharp.Test.TestOperator` (Section 13, Lemma 13.1, §13.1): the change to units of
`r₀` and the operator `𝓑`.

With `x = h y` one has `∫ φ 𝐞·p = h ∫ ẽ·ψ` with `ψ = φ(h ·) p`. The difference `ψ - 𝓑ψ` contains
two derivatives of `φ(h ·)`, so it is at most `C h²`, and it vanishes for `|h y| ≥ K`; this disk
has the area `π K² h⁻²`. The residual is measurable for every drift, since the density of the
resolvent is, so no hypothesis on its regularity is needed. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

namespace TestOperator

/-- The residual of a drift is measurable. -/
lemma measurable_residual {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) :
    Measurable (residual η b r) := by
  have hD : Res.IsData η (r ^ 2)⁻¹ b :=
    ⟨hη, by positivity, b.measurable_coe, b.norm_value_le⟩
  have hρ : Measurable (density η b r) := by
    refine Measurable.ennreal_toReal ?_
    exact ((Res.measurable_greenDensity hD).const_mul _).lintegral_prod_left'
      (μ := (volume : Measure Plane))
  have hs : Measurable (smoothing r) :=
    measurable_const.mul (Res.measurable_yukawa (r ^ 2)⁻¹)
  have hm : Measurable fun q : Plane × Plane =>
      (smoothing r (q.1 - q.2) * (η * density η b r q.2)) • b q.2 :=
    ((hs.comp (measurable_fst.sub measurable_snd)).mul
      ((hρ.comp measurable_snd).const_mul η)).smul (b.measurable_coe.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))).measurable

/-- The change of units `x = h y`. -/
lemma integral_units (S : Scales) (hr : 0 < S.r) (hr₀ : 0 < S.r₀) (b : Drift) (φ : Plane → ℝ) :
    ∫ x, φ x * ⟪rescale 0 S.r (S.r • residual S.η b S.r₀) x, unitX⟫ =
      S.h * ∫ y, ⟪S.trueField b y, φ (S.h • y) • unitX⟫ := by
  have hh : 0 < S.h := div_pos hr₀ hr
  have hrh : S.r * S.h = S.r₀ := by
    rw [Scales.h]
    field_simp
  set G : Plane → ℝ := fun x => φ x * ⟪rescale 0 S.r (S.r • residual S.η b S.r₀) x, unitX⟫
    with hG
  have e : ∀ y, G (S.h • y) = S.h⁻¹ * ⟪S.trueField b y, φ (S.h • y) • unitX⟫ := fun y => by
    have h1 : S.r • (S.h • y) = S.r₀ • y := by rw [smul_smul, hrh]
    have h2 : S.r = S.h⁻¹ * S.r₀ := by
      rw [← hrh]
      field_simp
    simp only [hG, Scales.trueField, rescale, Pi.smul_apply, zero_add, h1, real_inner_smul_left,
      real_inner_smul_right]
    linear_combination (φ (S.h • y) * ⟪residual S.η b S.r₀ (S.r₀ • y), unitX⟫) * h2
  have h1 := Measure.integral_comp_smul (volume : Measure Plane) G S.h
  rw [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
    abs_of_pos (inv_pos.2 (pow_pos hh 2))] at h1
  simp only [e] at h1
  rw [integral_const_mul] at h1
  change ∫ x, G x = _
  have h2 := hh.ne'
  field_simp at h1 ⊢
  linear_combination -h1

end TestOperator

open TestOperator LeadingB

/-- **`Sharp.Test.TestOperator`**. -/
theorem Sharp.Test.TestOperator.proof : Sharp.Test.TestOperator.Stmt := by
  intro φ K hφ
  set φ' : Plane → Plane := fun x => φ x • unitX with hφ'
  have hcd : ContDiff ℝ 2 φ' :=
    (hφ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)).smul contDiff_const
  have hcs : HasCompactSupport φ' := hφ.compact.smul_right
  have hsupp : tsupport φ' ⊆ Metric.ball 0 K :=
    (tsupport_smul_subset_left φ fun _ => unitX).trans hφ.support
  obtain ⟨M, hM⟩ := (hcd.continuous_iteratedFDeriv (m := 2) le_rfl).bounded_above_of_compact_support
    (hcs.iteratedFDeriv 2)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨6 * M * Real.pi * (|K| + 1) ^ 2 + 1, by positivity, ?_⟩
  intro S b δ hδ hη hr hr₀ hσ hb
  have hh : 0 < S.h := div_pos hr₀ hr
  set ψ : Plane → Plane := fun y => φ' (S.h • y) with hψ
  have hψc : ContDiff ℝ 2 ψ := hcd.comp (contDiff_id.const_smul S.h)
  have hψs : HasCompactSupport ψ := hcs.comp_smul hh.ne'
  have hF : Measurable (S.trueField b) := by
    have h : Measurable fun y => S.r₀ • residual S.η b S.r₀ (S.r₀ • y) :=
      ((measurable_residual hη.le hr₀ b).comp (measurable_const_smul S.r₀)).const_smul S.r₀
    have e : S.trueField b = fun y => S.r₀ • residual S.η b S.r₀ (S.r₀ • y) :=
      funext fun y => by simp only [Scales.trueField, rescale, Pi.smul_apply, zero_add]
    rw [e]
    exact h
  -- the bound on the residual where `ψ` does not vanish
  have hin : ∀ y, ‖S.h • y‖ < K → ‖S.trueField b y‖ ≤ δ := hb
  have hout : ∀ y, ¬‖S.h • y‖ < K → S.h • y ∉ tsupport φ' := fun y hy h =>
    hy (by simpa using hsupp h)
  have hint : ∀ g : Plane → Plane, Continuous g → HasCompactSupport g →
      (∀ y, ¬‖S.h • y‖ < K → g y = 0) → Integrable fun y => ⟪S.trueField b y, g y⟫ := by
    intro g hg hgs hg0
    refine (hg.norm.integrable_of_hasCompactSupport hgs.norm |>.const_mul δ).mono'
      (hF.inner hg.measurable).aestronglyMeasurable (.of_forall fun y => ?_)
    by_cases hy : ‖S.h • y‖ < K
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hin y hy) (norm_nonneg _))
    · simp [hg0 y hy]
  have hψ0 : ∀ y, ¬‖S.h • y‖ < K → ψ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (f := φ') (hout y hy)
  have hBc : Continuous (resolventOp S.σ ψ) := continuous_resolventOp hψc hσ
  have hBs : HasCompactSupport (resolventOp S.σ ψ) :=
    HasCompactSupport.intro hψs fun y hy => resolventOp_eq_zero hψc S.σ hy
  have hD : ∀ y, ‖iteratedFDeriv ℝ 2 ψ y‖ = S.h ^ 2 * ‖iteratedFDeriv ℝ 2 φ' (S.h • y)‖ :=
    fun y => norm_iteratedFDeriv_dilate hcd hh.le le_rfl y
  have hD0 : ∀ y, ¬‖S.h • y‖ < K → iteratedFDeriv ℝ 2 φ' (S.h • y) = 0 := fun y hy =>
    Function.notMem_support.1 fun h => hout y hy (support_iteratedFDeriv_subset 2 h)
  have hdiff : ∀ y, ‖ψ y - resolventOp S.σ ψ y‖ ≤
      6 * (S.h ^ 2 * ‖iteratedFDeriv ℝ 2 φ' (S.h • y)‖) := fun y => by
    rw [resolventOp_eq_sub hψc, sub_sub_cancel, ← hD, ← norm_fderiv_fderiv]
    exact norm_opFun_le hσ _
  have hB0 : ∀ y, ¬‖S.h • y‖ < K → resolventOp S.σ ψ y = 0 := fun y hy => by
    have h := hdiff y
    rw [hD0 y hy, norm_zero, mul_zero, mul_zero, norm_le_zero_iff, sub_eq_zero,
      hψ0 y hy] at h
    exact h.symm
  have i1 := hint ψ hψc.continuous hψs hψ0
  have i2 := hint _ hBc hBs hB0
  -- the difference
  set ρ : ℝ := (|K| + 1) / S.h with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set c : ℝ := δ * (6 * (S.h ^ 2 * M)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hbound : ∀ y, ‖⟪S.trueField b y, ψ y - resolventOp S.σ ψ y⟫‖ ≤
      (Metric.ball (0 : Plane) ρ).indicator (fun _ => c) y := fun y => by
    by_cases hy : ‖S.h • y‖ < K
    · have hy' : y ∈ Metric.ball (0 : Plane) ρ := by
        rw [mem_ball_zero_iff, hρ, lt_div_iff₀ hh]
        rw [norm_smul, Real.norm_of_nonneg hh.le, mul_comm] at hy
        exact hy.trans_le ((le_abs_self K).trans (by linarith))
      rw [indicator_of_mem hy']
      refine (norm_inner_le_norm _ _).trans (mul_le_mul (hin y hy) ((hdiff y).trans ?_)
        (norm_nonneg _) hδ)
      gcongr
      exact hM _
    · rw [hψ0 y hy, hB0 y hy, sub_self, inner_zero_right, norm_zero]
      exact indicator_nonneg (fun _ _ => hc0) _
  have hvol : volume.real (Metric.ball (0 : Plane) ρ) = ρ ^ 2 * Real.pi := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ0]
    simp [Real.pi_pos.le]
  have hI : ‖∫ y, ⟪S.trueField b y, ψ y - resolventOp S.σ ψ y⟫‖ ≤
      6 * M * Real.pi * (|K| + 1) ^ 2 * δ := by
    have hfin : volume (Metric.ball (0 : Plane) ρ) ≠ ∞ := measure_ball_lt_top.ne
    refine (norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const hfin)) (.of_forall hbound)).trans (le_of_eq ?_)
    rw [integral_indicator_const _ measurableSet_ball, hvol, smul_eq_mul, hc, hρ]
    field_simp
  have htrue : S.trueInt (fun y => φ (S.h • y) • unitX) b =
      ∫ y, ⟪S.trueField b y, resolventOp S.σ ψ y⟫ := rfl
  have hsub : (∫ y, ⟪S.trueField b y, φ (S.h • y) • unitX⟫) -
      (∫ y, ⟪S.trueField b y, resolventOp S.σ ψ y⟫) =
      ∫ y, ⟪S.trueField b y, ψ y - resolventOp S.σ ψ y⟫ := by
    have e : (fun y => ⟪S.trueField b y, φ (S.h • y) • unitX⟫) =
        fun y => ⟪S.trueField b y, ψ y⟫ := rfl
    rw [e, ← integral_sub i1 i2]
    simp only [inner_sub_right]
  rw [integral_units S hr hr₀, htrue, ← mul_sub, hsub, abs_mul, abs_of_pos hh,
    ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hI hh.le).trans ?_
  nlinarith [mul_nonneg hh.le hδ]

end PlanarDrift
