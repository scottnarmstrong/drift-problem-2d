module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Covariance

/-! The integral of `|cov[X(y), Y(y')]|` over `y` and `y'` is small if `X` and `Y` are close, in
`L¹(dy)` for every realization, to fields which are independent of each other (§5.2). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PlanarDrift.CovFields

/-- Covariances of functions which agree almost everywhere. -/
theorem covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    cov[X, Y; P] = cov[X', Y'; P] := by
  unfold covariance
  rw [integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ν : Measure α} [SFinite ν]

theorem cov_eq_sub {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ)
    (hXY : Integrable (fun ω => X ω * Y ω) μ) :
    cov[X, Y; μ] = ∫ ω, X ω * Y ω ∂μ - (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ := by
  set m := ∫ ω, X ω ∂μ
  set n := ∫ ω, Y ω ∂μ
  have h (ω : Ω) : (X ω - m) * (Y ω - n) = X ω * Y ω - X ω * n - (m * Y ω - m * n) := by ring
  have i₁ : Integrable (fun ω => X ω * n) μ := hX.mul_const n
  have i₂ : Integrable (fun ω => m * Y ω) μ := hY.const_mul m
  have i₃ : Integrable (fun ω => X ω * Y ω - X ω * n) μ := hXY.sub i₁
  have i₄ : Integrable (fun ω => m * Y ω - m * n) μ := i₂.sub (integrable_const _)
  calc cov[X, Y; μ] = ∫ ω, (X ω * Y ω - X ω * n - (m * Y ω - m * n)) ∂μ :=
        integral_congr_ae (.of_forall h)
    _ = ∫ ω, X ω * Y ω ∂μ - m * n := by
        rw [integral_sub i₃ i₄, integral_sub hXY i₁, integral_sub i₂ (integrable_const _),
          integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
        ring

/-- The bound at one pair of points. -/
private theorem enorm_cov_le {X Y X' Y' : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ)
    (hX' : Integrable X' μ) (hY' : Integrable Y' μ) (h : Integrable (fun ω => X ω * Y ω) μ)
    (hi : IndepFun X' Y' μ) :
    ‖cov[X, Y; μ]‖ₑ ≤ (∫⁻ ω, ‖X ω - X' ω‖ₑ * ‖Y ω‖ₑ ∂μ + ∫⁻ ω, ‖X' ω‖ₑ * ‖Y ω - Y' ω‖ₑ ∂μ) +
      ((∫⁻ ω, ‖X ω - X' ω‖ₑ ∂μ) * (∫⁻ ω, ‖Y ω‖ₑ ∂μ) +
        (∫⁻ ω, ‖X' ω‖ₑ ∂μ) * ∫⁻ ω, ‖Y ω - Y' ω‖ₑ ∂μ) := by
  have h' : Integrable (fun ω => X' ω * Y' ω) μ := hi.integrable_mul hX' hY'
  have h0 : ∫ ω, X' ω * Y' ω ∂μ = (∫ ω, X' ω ∂μ) * ∫ ω, Y' ω ∂μ :=
    hi.integral_fun_mul_eq_mul_integral hX'.aestronglyMeasurable hY'.aestronglyMeasurable
  have e : cov[X, Y; μ] = ∫ ω, (X ω * Y ω - X' ω * Y' ω) ∂μ -
      ((∫ ω, (X ω - X' ω) ∂μ) * (∫ ω, Y ω ∂μ) +
        (∫ ω, X' ω ∂μ) * ∫ ω, (Y ω - Y' ω) ∂μ) := by
    rw [cov_eq_sub hX hY h, integral_sub h h', integral_sub hX hX', integral_sub hY hY', h0]
    ring
  rw [e]
  refine enorm_sub_le.trans (add_le_add ?_ ((enorm_add_le _ _).trans ?_))
  · refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hm : AEMeasurable (fun ω => ‖X ω - X' ω‖ₑ * ‖Y ω‖ₑ) μ :=
      (hX.sub hX').aestronglyMeasurable.enorm.mul hY.aestronglyMeasurable.enorm
    rw [← lintegral_add_left' hm]
    refine lintegral_mono fun ω => ?_
    simp only [← enorm_mul]
    rw [show X ω * Y ω - X' ω * Y' ω = (X ω - X' ω) * Y ω + X' ω * (Y ω - Y' ω) by ring]
    exact enorm_add_le _ _
  · rw [enorm_mul, enorm_mul]
    gcongr <;> exact enorm_integral_le_lintegral_enorm _

private theorem meas_joint {U V : Ω → α → ℝ≥0∞} (hU : Measurable (Function.uncurry U))
    (hV : Measurable (Function.uncurry V)) :
    Measurable fun p : (α × α) × Ω => U p.2 p.1.1 * V p.2 p.1.2 :=
  (hU.comp (by fun_prop : Measurable fun p : (α × α) × Ω => (p.2, p.1.1))).mul
    (hV.comp (by fun_prop : Measurable fun p : (α × α) × Ω => (p.2, p.1.2)))

private theorem lintegral_swap_le {U : Ω → α → ℝ≥0∞}
    (hU : Measurable (Function.uncurry U)) {a : ℝ≥0∞} (ha : ∀ ω, ∫⁻ y, U ω y ∂ν ≤ a) :
    ∫⁻ y, ∫⁻ ω, U ω y ∂μ ∂ν ≤ a := by
  have hm : Measurable (Function.uncurry fun y ω => U ω y) := hU.comp measurable_swap
  rw [lintegral_lintegral_swap hm.aemeasurable]
  exact (lintegral_mono ha).trans (by simp)

private theorem joint_le {U V : Ω → α → ℝ≥0∞} (hU : Measurable (Function.uncurry U))
    (hV : Measurable (Function.uncurry V)) {a b : ℝ≥0∞} (ha : ∀ ω, ∫⁻ y, U ω y ∂ν ≤ a)
    (hb : ∀ ω, ∫⁻ y, V ω y ∂ν ≤ b) :
    ∫⁻ y, ∫⁻ y', ∫⁻ ω, U ω y * V ω y' ∂μ ∂ν ∂ν ≤ a * b := by
  calc _ ≤ ∫⁻ y, ∫⁻ ω, U ω y * b ∂μ ∂ν := by
        refine lintegral_mono fun y => ?_
        have hm : Measurable fun p : α × Ω => U p.2 y * V p.2 p.1 :=
          (hU.comp (by fun_prop : Measurable fun p : α × Ω => (p.2, y))).mul
            (hV.comp measurable_swap)
        rw [lintegral_lintegral_swap hm.aemeasurable]
        refine lintegral_mono fun ω => ?_
        rw [lintegral_const_mul _ hV.of_uncurry_left]
        exact mul_le_mul_right (hb ω) _
    _ ≤ a * b := by
        refine lintegral_swap_le (U := fun ω y => U ω y * b) (hU.mul_const b) fun ω => ?_
        rw [lintegral_mul_const _ hU.of_uncurry_left]
        exact mul_le_mul_left (ha ω) _

private theorem split_le {U V : Ω → α → ℝ≥0∞} (hU : Measurable (Function.uncurry U))
    (hV : Measurable (Function.uncurry V)) {a b : ℝ≥0∞} (ha : ∀ ω, ∫⁻ y, U ω y ∂ν ≤ a)
    (hb : ∀ ω, ∫⁻ y, V ω y ∂ν ≤ b) :
    ∫⁻ y, ∫⁻ y', (∫⁻ ω, U ω y ∂μ) * (∫⁻ ω, V ω y' ∂μ) ∂ν ∂ν ≤ a * b := by
  have mU : Measurable fun y => ∫⁻ ω, U ω y ∂μ := hU.lintegral_prod_left'
  have mV : Measurable fun y => ∫⁻ ω, V ω y ∂μ := hV.lintegral_prod_left'
  simp only [lintegral_const_mul _ mV]
  rw [lintegral_mul_const _ mU]
  exact mul_le_mul' (lintegral_swap_le hU ha) (lintegral_swap_le hV hb)

private theorem add_le {f g : α → α → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) {a b : ℝ≥0∞}
    (ha : ∫⁻ y, ∫⁻ y', f y y' ∂ν ∂ν ≤ a) (hb : ∫⁻ y, ∫⁻ y', g y y' ∂ν ∂ν ≤ b) :
    ∫⁻ y, ∫⁻ y', (f y y' + g y y') ∂ν ∂ν ≤ a + b := by
  have e (y : α) : ∫⁻ y', (f y y' + g y y') ∂ν = ∫⁻ y', f y y' ∂ν + ∫⁻ y', g y y' ∂ν :=
    lintegral_add_left hf.of_uncurry_left _
  simp only [e]
  rw [lintegral_add_left hf.lintegral_prod_right]
  exact add_le_add ha hb

private theorem integrable_field {X : Ω → α → ℝ} (hX : Measurable (Function.uncurry X))
    (h : ∀ ω, ∫⁻ y, ‖X ω y‖ₑ ∂ν ≤ 1) : Integrable (Function.uncurry X) (μ.prod ν) := by
  refine ⟨hX.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hX.enorm.aemeasurable]
  exact ((lintegral_mono h).trans (by simp)).trans_lt ENNReal.one_lt_top

/-- The integral of the covariances of two fields which are close to independent fields. -/
theorem lintegral_cov_le {X Y X' Y' : Ω → α → ℝ} (hX : Measurable (Function.uncurry X))
    (hY : Measurable (Function.uncurry Y)) (hX' : Measurable (Function.uncurry X'))
    (hY' : Measurable (Function.uncurry Y')) (h1 : ∀ ω, ∫⁻ y, ‖X ω y‖ₑ ∂ν ≤ 1)
    (h2 : ∀ ω, ∫⁻ y, ‖Y ω y‖ₑ ∂ν ≤ 1) (h1' : ∀ ω, ∫⁻ y, ‖X' ω y‖ₑ ∂ν ≤ 1)
    (h2' : ∀ ω, ∫⁻ y, ‖Y' ω y‖ₑ ∂ν ≤ 1) {δ : ℝ≥0∞} (d1 : ∀ ω, ∫⁻ y, ‖X ω y - X' ω y‖ₑ ∂ν ≤ δ)
    (d2 : ∀ ω, ∫⁻ y, ‖Y ω y - Y' ω y‖ₑ ∂ν ≤ δ)
    (hi : ∀ y y', IndepFun (fun ω => X' ω y) (fun ω => Y' ω y') μ) :
    ∫⁻ y, ∫⁻ y', ‖cov[fun ω => X ω y, fun ω => Y ω y'; μ]‖ₑ ∂ν ∂ν ≤ 4 * δ := by
  set D : Ω → α → ℝ≥0∞ := fun ω y => ‖X ω y - X' ω y‖ₑ
  set E : Ω → α → ℝ≥0∞ := fun ω y => ‖Y ω y - Y' ω y‖ₑ
  set U : Ω → α → ℝ≥0∞ := fun ω y => ‖Y ω y‖ₑ
  set V : Ω → α → ℝ≥0∞ := fun ω y => ‖X' ω y‖ₑ
  have mD : Measurable (Function.uncurry D) := (hX.sub hX').enorm
  have mE : Measurable (Function.uncurry E) := (hY.sub hY').enorm
  have mU : Measurable (Function.uncurry U) := hY.enorm
  have mV : Measurable (Function.uncurry V) := hX'.enorm
  have mj {A B : Ω → α → ℝ≥0∞} (hA : Measurable (Function.uncurry A))
      (hB : Measurable (Function.uncurry B)) :
      Measurable fun q : α × α => ∫⁻ ω, A ω q.1 * B ω q.2 ∂μ :=
    (meas_joint hA hB).lintegral_prod_right'
  have ms {A B : Ω → α → ℝ≥0∞} (hA : Measurable (Function.uncurry A))
      (hB : Measurable (Function.uncurry B)) :
      Measurable fun q : α × α => (∫⁻ ω, A ω q.1 ∂μ) * ∫⁻ ω, B ω q.2 ∂μ :=
    (hA.lintegral_prod_left'.comp measurable_fst).mul (hB.lintegral_prod_left'.comp measurable_snd)
  have iXY : Integrable (fun p : Ω × α × α => X p.1 p.2.1 * Y p.1 p.2.2) (μ.prod (ν.prod ν)) := by
    have hm : Measurable fun p : Ω × α × α => X p.1 p.2.1 * Y p.1 p.2.2 :=
      (hX.comp (by fun_prop : Measurable fun p : Ω × α × α => (p.1, p.2.1))).mul
        (hY.comp (by fun_prop : Measurable fun p : Ω × α × α => (p.1, p.2.2)))
    refine integrable_field (X := fun ω (q : α × α) => X ω q.1 * Y ω q.2) hm fun ω => ?_
    simp only [enorm_mul]
    rw [lintegral_prod_mul hX.of_uncurry_left.enorm.aemeasurable
      hY.of_uncurry_left.enorm.aemeasurable]
    exact (mul_le_mul' (h1 ω) (h2 ω)).trans (by simp)
  have hae : ∀ᵐ y ∂ν, ∀ᵐ y' ∂ν, ‖cov[fun ω => X ω y, fun ω => Y ω y'; μ]‖ₑ ≤
      (∫⁻ ω, D ω y * U ω y' ∂μ + ∫⁻ ω, V ω y * E ω y' ∂μ) +
      ((∫⁻ ω, D ω y ∂μ) * (∫⁻ ω, U ω y' ∂μ) + (∫⁻ ω, V ω y ∂μ) * ∫⁻ ω, E ω y' ∂μ) := by
    filter_upwards [(integrable_field (μ := μ) hX h1).prod_left_ae,
      (integrable_field (μ := μ) hX' h1').prod_left_ae,
      Measure.ae_ae_of_ae_prod iXY.prod_left_ae] with y a1 a2 a3
    filter_upwards [(integrable_field (μ := μ) hY h2).prod_left_ae,
      (integrable_field (μ := μ) hY' h2').prod_left_ae, a3] with y' b1 b2 b3
    exact enorm_cov_le a1 b1 a2 b2 b3 (hi y y')
  refine (lintegral_mono_ae (hae.mono fun y hy => lintegral_mono_ae hy)).trans ?_
  have s1 := joint_le (μ := μ) mD mU d1 h2
  have s2 := joint_le (μ := μ) mV mE h1' d2
  have s3 := split_le (μ := μ) mD mU d1 h2
  have s4 := split_le (μ := μ) mV mE h1' d2
  refine (add_le (mj mD mU |>.add (mj mV mE)) (add_le (mj mD mU) s1 s2)
    (add_le (ms mD mU) s3 s4)).trans (le_of_eq ?_)
  ring

end PlanarDrift.CovFields
