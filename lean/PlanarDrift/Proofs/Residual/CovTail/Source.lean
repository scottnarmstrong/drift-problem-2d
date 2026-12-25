module

public import PlanarDrift.Defs.Residual
public import PlanarDrift.Proofs.Bg.Kernels.ExpDecay
public import PlanarDrift.Proofs.Model.Covariance.Fields
public import Mathlib.Analysis.Complex.ExponentialBounds
public import PlanarDrift.Proofs.Closing.Model1

/-! For `Residual.CovTail`, §11.4: the variable `∫ ẽ·v`, for a field `v` with values at most
`M` and support near `z`, is the integral of `𝖯_{r₀} F` over the plane, where
`F(x) = r₀ η b(x)·((1-Δ)⁻¹v)(x/r₀)/r₀²` is at most `(K/r₀) e^{-|x/r₀-z|/4}` in absolute value and
depends at each point on the drift at this point only. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.CovTail

/-- `r⁻² ((1-Δ)⁻¹v)(x/r)`, the integral of `G_r(r y - x) v(y)` over `y`. -/
@[expose] noncomputable def smear (r : ℝ) (v : Plane → Plane) (x : Plane) : Plane :=
  ∫ y, smoothing r (r • y - x) • v y

/-- The function `F` of §11.4. -/
@[expose] noncomputable def source (η r : ℝ) (v : Plane → Plane) (b : Drift) (x : Plane) : ℝ :=
  r * η * ⟪b x, smear r v x⟫

variable {r M : ℝ} {v : Plane → Plane} {a : Plane}

/-- What is used about the field `v = 𝓑(ω_z p)`. -/
structure Bump (v : Plane → Plane) (a : Plane) (M : ℝ) : Prop where
  cont : Continuous v
  le : ∀ y, ‖v y‖ ≤ M
  supp : ∀ y, v y ≠ 0 → ‖y - a‖ ≤ 3

lemma Bump.nonneg (h : Bump v a M) : 0 ≤ M := (norm_nonneg _).trans (h.le 0)

lemma Bump.compact (h : Bump v a M) : HasCompactSupport v :=
  HasCompactSupport.intro (isCompact_closedBall a 3) fun y hy => by
    by_contra h'
    exact hy (by simpa [dist_eq_norm] using h.supp y h')

lemma Bump.integrable (h : Bump v a M) : Integrable v :=
  h.cont.integrable_of_hasCompactSupport h.compact

lemma smoothing_eq (hr : 0 < r) (y x : Plane) :
    smoothing r (r • y - x) = (r ^ 2)⁻¹ * yukawa 1 (y - r⁻¹ • x) := by
  rw [smoothing, Kernels.yukawa_scale (by positivity), Real.sqrt_inv, Real.sqrt_sq hr.le, smul_sub,
    inv_smul_smul₀ hr.ne']

/-- `∫ G(x) e^{|x|/4} dx`. -/
@[expose] noncomputable def expMass : ℝ := ∫ z : Plane, yukawa 1 z * Real.exp (1 / 4 * ‖z‖)

lemma integrable_expMass : Integrable fun z : Plane => yukawa 1 z * Real.exp (1 / 4 * ‖z‖) :=
  Kernels.integrable_yukawa_mul_exp one_pos (by rw [Real.sqrt_one]; norm_num)

lemma expMass_nonneg : 0 ≤ expMass :=
  integral_nonneg fun _ => mul_nonneg (Kernels.yukawa_nonneg _ _) (Real.exp_pos _).le

/-- `|r⁻²((1-Δ)⁻¹v)(x/r)| ≤ C r⁻² e^{-|x/r-a|/4}`. -/
lemma norm_smear_le (h : Bump v a M) (hr : 0 < r) (x : Plane) :
    ‖smear r v x‖ ≤ (r ^ 2)⁻¹ * (3 * M * expMass) * Real.exp (-(1 / 4 * ‖r⁻¹ • x - a‖)) := by
  have hM := h.nonneg
  set E := Real.exp (-(1 / 4 * ‖r⁻¹ • x - a‖)) with hE
  have hi : Integrable fun y : Plane => (r ^ 2)⁻¹ * (3 * M) * E *
      (yukawa 1 (y - r⁻¹ • x) * Real.exp (1 / 4 * ‖y - r⁻¹ • x‖)) :=
    (integrable_expMass.comp_sub_right (r⁻¹ • x)).const_mul _
  have he : ∫ y : Plane, (r ^ 2)⁻¹ * (3 * M) * E *
      (yukawa 1 (y - r⁻¹ • x) * Real.exp (1 / 4 * ‖y - r⁻¹ • x‖)) =
      (r ^ 2)⁻¹ * (3 * M * expMass) * E := by
    rw [integral_const_mul, integral_sub_right_eq_self (μ := (volume : Measure Plane))
      (fun z : Plane => yukawa 1 z * Real.exp (1 / 4 * ‖z‖)) (r⁻¹ • x), ← expMass]
    ring
  rw [← he]
  refine norm_integral_le_of_norm_le hi (.of_forall fun y => ?_)
  have hy := Kernels.yukawa_nonneg 1 (y - r⁻¹ • x)
  rw [norm_smul, smoothing_eq hr, Real.norm_of_nonneg (by positivity)]
  by_cases h0 : v y = 0
  · rw [h0, norm_zero, mul_zero]
    positivity
  have h1 : 1 ≤ 3 * (E * Real.exp (1 / 4 * ‖y - r⁻¹ • x‖)) := by
    have h2 : ‖r⁻¹ • x - a‖ ≤ ‖y - r⁻¹ • x‖ + ‖y - a‖ := by
      rw [show r⁻¹ • x - a = (y - a) - (y - r⁻¹ • x) by abel, add_comm]
      exact norm_sub_le _ _
    have h3 := h.supp y h0
    have h4 : Real.exp (-1) ≤ E * Real.exp (1 / 4 * ‖y - r⁻¹ • x‖) := by
      rw [hE, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h5 : 1 ≤ 3 * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith [Real.exp_one_lt_three]
    linarith
  calc (r ^ 2)⁻¹ * yukawa 1 (y - r⁻¹ • x) * ‖v y‖
      ≤ (r ^ 2)⁻¹ * yukawa 1 (y - r⁻¹ • x) * M := by gcongr; exact h.le y
    _ ≤ (r ^ 2)⁻¹ * yukawa 1 (y - r⁻¹ • x) * M *
          (3 * (E * Real.exp (1 / 4 * ‖y - r⁻¹ • x‖))) :=
        le_mul_of_one_le_right (by positivity) h1
    _ = _ := by ring

lemma measurable_smear (h : Bump v a M) (r : ℝ) : Measurable (smear r v) := by
  have h1 : Measurable fun p : Plane × Plane => smoothing r (r • p.2 - p.1) • v p.2 :=
    ((SmallA.measurable_smoothing r).comp (by fun_prop)).smul
      (h.cont.measurable.comp measurable_snd)
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))).measurable

variable {η : ℝ}

lemma measurable_source (h : Bump v a M) (η r : ℝ) :
    Measurable fun q : Drift × Plane => source η r v q.1 q.2 :=
  (Drift.measurable_value.inner ((measurable_smear h r).comp measurable_snd)).const_mul _

/-- `|F| ≤ (K/r) e^{-|x/r-a|/4}`. -/
lemma abs_source_le (h : Bump v a M) (hη : η ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (b : Drift)
    (x : Plane) : |source η r v b x| ≤
      3 * M * expMass / r * Real.exp (-(1 / 4 * ‖r⁻¹ • x - a‖)) := by
  have h1 := norm_smear_le h hr x
  have hK : 0 ≤ 3 * M * expMass := mul_nonneg (by linarith [h.nonneg]) expMass_nonneg
  rw [source, abs_mul, abs_of_nonneg (mul_nonneg hr.le hη.1)]
  calc r * η * |⟪b x, smear r v x⟫| ≤ r * 1 * (1 * ‖smear r v x‖) := by
        gcongr
        · exact hη.2
        · exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact b.norm_value_le x)
    _ ≤ r * 1 * (1 * ((r ^ 2)⁻¹ * (3 * M * expMass) *
          Real.exp (-(1 / 4 * ‖r⁻¹ • x - a‖)))) := by gcongr
    _ = _ := by field_simp

/-- The value of `F` at a point depends on the drift at this point only. -/
lemma source_cut {U : Set Plane} (hU : MeasurableSet U) (b : Drift) :
    ∀ᵐ x, x ∈ U → source η r v (Drift.cut U b) x = source η r v b x := by
  filter_upwards [Drift.cut_ae_eq b hU] with x hx hxU
  rw [source, source, hx, indicator_of_mem hxU]

lemma integrable_exp_norm {β : ℝ} (hβ : 0 < β) (hr : 0 < r) (a : Plane) :
    Integrable fun x : Plane => Real.exp (-(β * ‖r⁻¹ • x - a‖)) := by
  have h1 : Integrable fun x : Plane => Real.exp (-(β * ‖x‖)) := by
    simpa using Kernels.integrable_norm_rpow_mul_exp (a := 0) (by norm_num) hβ
  have h2 := (h1.comp_sub_right a).comp_smul (inv_ne_zero hr.ne')
  exact h2

lemma integrable_source (h : Bump v a M) (hη : η ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (b : Drift) :
    Integrable (source η r v b) :=
  ((integrable_exp_norm (by norm_num : (0 : ℝ) < 1 / 4) hr a).const_mul _).mono'
    ((measurable_source h η r).comp measurable_prodMk_left).aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_source_le h hη hr b x)

/-- `∫ ẽ·v = ∫ 𝖯_r F`, §11.4. -/
lemma integral_residual_eq (h : Bump v a M) (hη : η ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (b : Drift) :
    ∫ y, ⟪rescale 0 r (r • residual η b r) y, v y⟫ =
      ∫ x, resolventMean η b r (source η r v b) x := by
  obtain ⟨C, hC1, hC⟩ := Gauge.Density.proof (η * r)
  obtain ⟨hc, hd, -⟩ := hC η r b hη.1 hr le_rfl b.measurable_coe b.norm_value_le
  have hd0 (x : Plane) : 0 ≤ density η b r x := (by positivity : (0 : ℝ) ≤ C⁻¹).trans (hd x).1
  rw [((Gauge.Duality.proof η r b hη.1 hr b.measurable_coe b.norm_value_le).2 _
    (integrable_source h hη hr b)).2.2]
  set f : Plane → Plane → Plane := fun y x =>
    (smoothing r (r • y - x) * (η * density η b r x)) • b x with hf
  have hfm : Measurable (Function.uncurry f) :=
    ((((SmallA.measurable_smoothing r).comp (by fun_prop)).mul
      ((hc.measurable.comp measurable_snd).const_mul η))).smul
        (b.measurable_coe.comp measurable_snd)
  have hfle (y x : Plane) : ‖f y x‖ ≤ η * C * smoothing r (r • y - x) := by
    have h1 := SmallA.smoothing_nonneg r (r • y - x)
    have h2 := hη.1
    have h3 := hd0 x
    rw [hf]
    simp only
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ smoothing r (r • y - x) * (η * C) * 1 := by
          gcongr
          · exact (hd x).2
          · exact b.norm_value_le x
      _ = _ := by ring
  have hsi (y : Plane) : Integrable fun x => smoothing r (r • y - x) :=
    (SmallA.integrable_smoothing hr).comp_sub_left (r • y)
  have hfi (y : Plane) : Integrable (f y) :=
    ((hsi y).const_mul (η * C)).mono' (hfm.comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall (hfle y))
  have hprod : Integrable (Function.uncurry fun y x => r * ⟪f y x, v y⟫)
      (volume.prod volume) := by
    have hm : Measurable (Function.uncurry fun y x => r * ⟪f y x, v y⟫) :=
      (hfm.inner (h.cont.measurable.comp measurable_fst)).const_mul r
    refine (integrable_prod_iff hm.aestronglyMeasurable).2
      ⟨.of_forall fun y => ((hfi y).inner_const (v y)).const_mul r, ?_⟩
    refine (h.integrable.norm.const_mul (r * (η * C))).mono'
      hm.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have e : ∫ x, r * (η * C * smoothing r (r • y - x) * ‖v y‖) = r * (η * C) * ‖v y‖ := by
      rw [integral_const_mul, integral_mul_const, integral_const_mul,
        integral_sub_left_eq_self (smoothing r) volume (r • y),
        SmallA.integral_smoothing hr]
      ring
    rw [← e]
    refine integral_mono (((hfi y).inner_const (v y)).const_mul r).norm
      ((((hsi y).const_mul (η * C)).mul_const ‖v y‖).const_mul r) fun x => ?_
    simp only [Function.uncurry_apply_pair]
    rw [norm_mul, Real.norm_of_nonneg hr.le]
    gcongr
    exact (norm_inner_le_norm _ _).trans (by gcongr; exact hfle y x)
  calc _ = ∫ y, ∫ x, r * ⟪f y x, v y⟫ := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [rescale, Pi.smul_apply, zero_add, real_inner_smul_left]
        rw [integral_const_mul]
        congr 1
        rw [residual, real_inner_comm, ← integral_inner (hfi y)]
        exact integral_congr_ae (.of_forall fun x => real_inner_comm _ _)
    _ = ∫ x, ∫ y, r * ⟪f y x, v y⟫ := integral_integral_swap hprod
    _ = _ := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        have hi : Integrable fun y => smoothing r (r • y - x) • v y := by
          have h1 : Integrable fun y : Plane => smoothing r (r • y - x) :=
            ((SmallA.integrable_smoothing hr).comp_sub_right x).comp_smul hr.ne'
          exact h1.smul_bdd (C := M) h.cont.aestronglyMeasurable (.of_forall h.le)
        simp only [source, smear]
        rw [← integral_inner hi, ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [hf, real_inner_smul_left, real_inner_smul_right]
        ring

end PlanarDrift.CovTail
