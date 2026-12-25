module

public import PlanarDrift.Statements.Elliptic.Small
public import PlanarDrift.Statements.Elliptic.Gauge
public import PlanarDrift.Proofs.Elliptic.SmallB.Periodic
import PlanarDrift.Proofs.Bg.Kernels.YukawaBasic
import PlanarDrift.Proofs.Elliptic.SmallB.Cells
import PlanarDrift.Proofs.Model.Drift.Mean
import PlanarDrift.Proofs.Bg.Basic.Vector
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! Target `BC.Remainder.Stmt`: the residual and its linear part differ by `C(η + (ηr)²)`,
(5.3), §5.1. Hypotheses which are proved elsewhere: `BC.Series` for `ρ_r - 1`,
`Gauge.Divergence` for the continuity of `ρ_r`. -/

public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift

namespace SmallB

/-- `G_r * (ηF)` for a field `F`. -/
@[expose] noncomputable def smoothField (η r : ℝ) (F : Plane → Plane) (x : Plane) : Plane :=
  ∫ y, (η * smoothing r (x - y)) • F y

variable {η r : ℝ} {F : Plane → Plane} {B : ℝ}

theorem integrable_smoothField (hr : 0 < r) (hF : Measurable F) (hB : ∀ x, ‖F x‖ ≤ B)
    (x : Plane) : Integrable fun y => (η * smoothing r (x - y)) • F y :=
  ((((Kernels.integrable_yukawa (by positivity)).comp_sub_left x).const_mul _).const_mul η).smul_bdd
    B hF.aestronglyMeasurable (.of_forall hB)

theorem smoothField_apply (hr : 0 < r) (hF : Measurable F) (hB : ∀ x, ‖F x‖ ≤ B) (x : Plane)
    (i : Fin 2) :
    smoothField η r F x i = η * (r ^ 2)⁻¹ * yconv (r ^ 2)⁻¹ (fun y => F y i) x := by
  have h := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integral_comp_comm
    (integrable_smoothField (η := η) hr hF hB x)
  rw [smoothField, yconv, ← integral_const_mul]
  refine h.symm.trans (integral_congr_ae (.of_forall fun y => ?_))
  change η * smoothing r (x - y) * F y i = _
  simp only [smoothing]
  ring

theorem abs_component_le (hB : ∀ x, ‖F x‖ ≤ B) (i : Fin 2) (x : Plane) : |F x i| ≤ B :=
  (PiLp.norm_apply_le (F x) i).trans (hB x)

theorem measurable_component (hF : Measurable F) (i : Fin 2) : Measurable fun x => F x i :=
  (by fun_prop : Measurable fun y : Plane => y i).comp hF

theorem contDiff_smoothField (hr : 0 < r) (hF : Measurable F) (hB : ∀ x, ‖F x‖ ≤ B) :
    ContDiff ℝ 1 (smoothField η r F) := by
  rw [contDiff_euclidean]
  intro i
  simp only [smoothField_apply hr hF hB]
  exact contDiff_const.mul (yconv_facts (by positivity)
    (measurable_component hF i).aestronglyMeasurable (abs_component_le hB i)).1

/-- Bounds of the convolutions of the components are bounds of the field. -/
theorem smoothField_bounds (hη : 0 ≤ η) (hr : 0 < r) (hF : Measurable F) (hB : ∀ x, ‖F x‖ ≤ B)
    {A A' : ℝ} (x : Plane) (hA : ∀ i, |yconv (r ^ 2)⁻¹ (fun y => F y i) x| ≤ A)
    (hA' : ∀ i, ‖fderiv ℝ (yconv (r ^ 2)⁻¹ (fun y => F y i)) x‖ ≤ A') :
    ‖smoothField η r F x‖ ≤ 2 * (η * (r ^ 2)⁻¹ * A) ∧
      ‖fderiv ℝ (smoothField η r F) x‖ ≤ 2 * (η * (r ^ 2)⁻¹ * A') := by
  have h0 : 0 ≤ η * (r ^ 2)⁻¹ := by positivity
  have hA0 : 0 ≤ A' := (norm_nonneg _).trans (hA' 0)
  constructor
  · refine Basic.norm_le_two_mul fun i => ?_
    rw [smoothField_apply hr hF hB, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hA i) h0
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine (Basic.norm_le_two_mul (K := η * (r ^ 2)⁻¹ * A' * ‖v‖) fun i => ?_).trans_eq (by ring)
    have hd := (yconv_facts (θ := (r ^ 2)⁻¹) (by positivity)
      (measurable_component hF i).aestronglyMeasurable
      (abs_component_le hB i)).1.differentiable one_ne_zero x
    rw [Basic.fderiv_apply_coord (contDiff_smoothField hr hF hB)]
    simp only [smoothField_apply hr hF hB]
    rw [fderiv_const_mul hd]
    change |η * (r ^ 2)⁻¹ * fderiv ℝ (yconv (r ^ 2)⁻¹ fun y => F y i) x v| ≤ _
    rw [abs_mul, abs_of_nonneg h0, mul_assoc _ A']
    refine mul_le_mul_of_nonneg_left ?_ h0
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hA' i) (norm_nonneg _))

/-- The convolution with a bounded field. -/
theorem smoothField_le (hη : 0 ≤ η) (hr : 0 < r) (hF : Measurable F) (hB : ∀ x, ‖F x‖ ≤ B)
    (x : Plane) : ‖r • smoothField η r F x‖ ≤ 4 * (η * r * B) ∧
      ‖r ^ 2 • fderiv ℝ (smoothField η r F) x‖ ≤ 4 * (η * r * B) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  have hf (i : Fin 2) := yconv_facts hθ (measurable_component hF i).aestronglyMeasurable
    (abs_component_le hB i)
  obtain ⟨h1, h2⟩ := smoothField_bounds hη hr hF hB x (fun i => (hf i).2.1 x) fun i => (hf i).2.2 x
  have hs : √(r ^ 2)⁻¹ = r⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
  have hp : 0 ≤ η * r * B := by positivity
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (by positivity)]
  constructor
  · refine (mul_le_mul_of_nonneg_left h1 hr.le).trans ?_
    have : r * (2 * (η * (r ^ 2)⁻¹ * (B / (r ^ 2)⁻¹))) = 2 * (η * r * B) := by field_simp
    linarith
  · refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [hs]
    have : r ^ 2 * (2 * (η * (r ^ 2)⁻¹ * (B * (Real.pi / 2 / r⁻¹)))) = Real.pi * (η * r * B) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right Real.pi_le_four hp

theorem linearResidual_eq (μ : Measure Drift) (η r : ℝ) (b : Drift) :
    linearResidual μ η r b = smoothField η r fun y => b y - meanDrift μ y := rfl

/-- The part of `𝔼𝐛`, §5.1. -/
theorem exists_mean_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η r : ℝ), IsDriftLaw μ Q → 0 < η → 1 ≤ r →
      ∀ x, ‖r • smoothField η r (meanDrift μ) x‖ ≤ C * η ∧
        ‖r ^ 2 • fderiv ℝ (smoothField η r (meanDrift μ)) x‖ ≤ C * η := by
  obtain ⟨C, hC, hP⟩ := exists_periodic_bound
  refine ⟨2 * C, by positivity, fun μ _ Q η r hμ hη hr x => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  obtain ⟨hp, h0, -⟩ := Drift.Mean.proof μ Q hμ
  have hmm : Measurable (meanDrift μ) := measurable_meanDrift
  have hm1 := norm_meanDrift_le (μ := μ)
  have key (i : Fin 2) (x : Plane) : |yconv (r ^ 2)⁻¹ (fun y => meanDrift μ y i) x| ≤ C ∧
      ‖fderiv ℝ (yconv (r ^ 2)⁻¹ (fun y => meanDrift μ y i)) x‖ ≤ C := by
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_periodic (measurable_component hmm i)
      (abs_component_le hm1 i) fun k => (hp k).mono fun x hx => congrArg (fun v : Plane => v i) hx
    have e : yconv (r ^ 2)⁻¹ (fun y => meanDrift μ y i) = yconv (r ^ 2)⁻¹ g := by
      funext x
      exact integral_congr_ae (g4.mono fun y hy => by simp only [hy])
    have hcell : IntegrableOn (meanDrift μ) unitCell :=
      BgMean.integrableOn_unitCell
        ((memLp_top_of_bound hmm.aestronglyMeasurable 1 (.of_forall hm1)).locallyIntegrable le_top)
    have g0 : ∫ x in unitCell, g x = 0 := by
      rw [integral_congr_ae (ae_restrict_of_ae g4)]
      have h2 := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integral_comp_comm hcell
      refine h2.trans ?_
      have h3 : ∫ x in unitCell, meanDrift μ x = 0 := h0
      rw [h3, map_zero]
    rw [e]
    exact hP _ g (by positivity) (inv_le_one_of_one_le₀ hr2) g1 g2 g3 g0 x
  obtain ⟨h1, h2⟩ := smoothField_bounds hη.le hr0 hmm hm1 x (fun i => (key i x).1)
    fun i => (key i x).2
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg (by positivity)]
  constructor
  · refine (mul_le_mul_of_nonneg_left h1 hr0.le).trans ?_
    have h3 : r * (2 * (η * (r ^ 2)⁻¹ * C)) = 2 * C * η * r⁻¹ := by field_simp
    rw [h3]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hr)
  · refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    field_simp

end SmallB

open SmallB

/-- (5.3), §5.1. -/
theorem BC.Remainder.proof_of (hS : BC.Series.Stmt) (hD : Gauge.Divergence.Stmt) :
    BC.Remainder.Stmt := by
  obtain ⟨C₁, c, hC₁, hc, hS⟩ := hS
  obtain ⟨C₂, hC₂, hM⟩ := exists_mean_bound
  refine ⟨4 * C₁ + C₂, c, by positivity, hc, fun μ _ Q η r hμ hη hr hηr b => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hb := b.measurable_coe
  have hb1 := b.norm_value_le
  obtain ⟨hS, -⟩ := hS η r b hη hr0 hηr hb hb1
  obtain ⟨hR, hdiv⟩ := hD η r b hη.le hr0 hb hb1
  have hmm : Measurable (meanDrift μ) := measurable_meanDrift
  have hm1 := norm_meanDrift_le (μ := μ)
  have hρ : Measurable (density η b r) := by
    have h1 : density η b r = fun x => r ^ 2 * divergence (residual η b r) x + 1 := by
      funext x; linarith [hdiv x]
    have h2 := hR.continuous_fderiv one_ne_zero
    have h3 : Continuous (divergence (residual η b r)) := by
      unfold divergence; fun_prop
    rw [h1]
    exact ((continuous_const.mul h3).add continuous_const).measurable
  -- the three fields
  have f1 : Measurable fun y => b y - meanDrift μ y := hb.sub hmm
  have f1b (y : Plane) : ‖b y - meanDrift μ y‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [hb1 y, hm1 y])
  have f2 : Measurable fun y => (density η b r y - 1) • b y := (hρ.sub_const 1).smul hb
  have f2b (y : Plane) : ‖(density η b r y - 1) • b y‖ ≤ C₁ * (η * r) := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb1 y)).trans (hS y).1
  have hL : ContDiff ℝ 1 (linearResidual μ η r b) := contDiff_smoothField hr0 f1 f1b
  have e : residual η b r = fun x => linearResidual μ η r b x +
      (smoothField η r (fun y => (density η b r y - 1) • b y) x +
        smoothField η r (meanDrift μ) x) := by
    funext x
    have j1 := integrable_smoothField (η := η) hr0 f1 f1b x
    have j2 := integrable_smoothField (η := η) hr0 f2 f2b x
    have j3 := integrable_smoothField (η := η) hr0 hmm hm1 x
    rw [linearResidual_eq, smoothField, smoothField, smoothField, ← integral_add j2 j3]
    refine Eq.trans ?_ (integral_add j1 (j2.add j3))
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    module
  have d2 := (contDiff_smoothField (η := η) hr0 f2 f2b).differentiable one_ne_zero
  have d3 := (contDiff_smoothField (η := η) hr0 hmm hm1).differentiable one_ne_zero
  refine ⟨hL, fun x => ?_⟩
  obtain ⟨a1, a2⟩ := smoothField_le hη.le hr0 f2 f2b x
  obtain ⟨m1, m2⟩ := hM μ Q η r hμ hη hr x
  have hfin : 4 * (η * r * (C₁ * (η * r))) + C₂ * η ≤ (4 * C₁ + C₂) * (η + (η * r) ^ 2) := by
    have h1 : 0 ≤ C₁ * η := by positivity
    have h2 : 0 ≤ C₂ * (η * r) ^ 2 := by positivity
    nlinarith
  have e1 := congrFun e x
  have e2 : fderiv ℝ (residual η b r) x = fderiv ℝ (linearResidual μ η r b) x +
      (fderiv ℝ (smoothField η r fun y => (density η b r y - 1) • b y) x +
        fderiv ℝ (smoothField η r (meanDrift μ)) x) := by
    conv_lhs => rw [e]
    rw [fderiv_fun_add (hL.differentiable one_ne_zero x) ((d2 x).fun_add (d3 x)),
      fderiv_fun_add (d2 x) (d3 x)]
  constructor
  · rw [e1, add_sub_cancel_left, smul_add]
    exact (norm_add_le _ _).trans ((add_le_add a1 m1).trans hfin)
  · rw [e2, add_sub_cancel_left, smul_add]
    exact (norm_add_le _ _).trans ((add_le_add a2 m2).trans hfin)

end PlanarDrift
