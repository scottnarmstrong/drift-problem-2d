module

public import PlanarDrift.Proofs.Bg.Kernels.HeatSemigroup
public import PlanarDrift.Proofs.Bg.Kernels.Radial
public import PlanarDrift.Proofs.Bg.Kernels.YukawaDeriv
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! `Bg.YukawaBasic` (§5.1): the integrals over the plane by Fubini's theorem from
those of the heat kernel, and the norms in `Lᵖ` from the bounds of `Bg.YukawaDeriv`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Kernels

theorem yukawa_pos {θ : ℝ} (hθ : 0 < θ) {x : Plane} (hx : x ≠ 0) : 0 < yukawa θ x := by
  have h0 : ∀ t ∈ Ioi (0 : ℝ), 0 < Real.exp (-(θ * t)) * heat t x := fun t ht =>
    mul_pos (Real.exp_pos _) (heat_pos ht x)
  unfold yukawa
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (h0 t ht).le) (integrableOn_yukawa hθ hx)]
  have h1 : Ioi (0 : ℝ) ⊆ Function.support fun t => Real.exp (-(θ * t)) * heat t x :=
    fun t ht => (h0 t ht).ne'
  rw [inter_eq_self_of_subset_right h1]
  simp

theorem yukawa_neg (θ : ℝ) (x : Plane) : yukawa θ (-x) = yukawa θ x := by
  simp only [yukawa, heat_neg]

theorem yukawa_scale {θ : ℝ} (hθ : 0 < θ) (x : Plane) : yukawa θ x = yukawa 1 (√θ • x) := by
  have h := integral_comp_mul_left_Ioi
    (fun s => Real.exp (-s) * heat (s / θ) x) 0 hθ
  simp only [mul_zero, mul_div_cancel_left₀ _ hθ.ne', smul_eq_mul] at h
  unfold yukawa
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [heat_smul (by positivity), Real.sq_sqrt hθ.le, one_mul]
  ring

theorem measurable_heat : Measurable fun p : ℝ × Plane => heat p.1 p.2 := by
  unfold heat; fun_prop

theorem measurable_gradient_heat : Measurable fun p : ℝ × Plane => ∇ (heat p.1) p.2 := by
  simp_rw [gradient_heat]
  exact ((by fun_prop : Measurable fun p : ℝ × Plane => -(2 * p.1)⁻¹).mul measurable_heat).smul
    measurable_snd

theorem integrable_prod_heat {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun p : ℝ × Plane => Real.exp (-(θ * p.1)) * heat p.1 p.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hm : Measurable fun p : ℝ × Plane => Real.exp (-(θ * p.1)) * heat p.1 p.2 :=
    (by fun_prop : Measurable fun p : ℝ × Plane => Real.exp (-(θ * p.1))).mul measurable_heat
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (integrable_heat ht).const_mul _
  · refine (integrableOn_exp_neg_mul_Ioi hθ).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp_rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg
      (heat_nonneg ht _)]
    rw [integral_const_mul, integral_heat ht, mul_one]

theorem integrable_yukawa {θ : ℝ} (hθ : 0 < θ) : Integrable (yukawa θ) :=
  (integrable_prod_heat hθ).integral_prod_right

theorem integral_yukawa {θ : ℝ} (hθ : 0 < θ) : ∫ x, yukawa θ x = θ⁻¹ := by
  unfold yukawa
  rw [← integral_integral_swap (f := fun t x => Real.exp (-(θ * t)) * heat t x)
    (integrable_prod_heat hθ), ← integral_exp_neg_mul_Ioi hθ]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [integral_const_mul, integral_heat ht, mul_one]

theorem integrableOn_exp_mul_rpow_neg_half {θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(θ * t)) * t ^ (-(1 / 2) : ℝ)) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (p := 1) (b := θ) (by norm_num)
    one_pos hθ).congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]
  ring

theorem integral_exp_mul_rpow_neg_half {θ : ℝ} (hθ : 0 < θ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) * t ^ (-(1 / 2) : ℝ) = √Real.pi / √θ := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -(1 / 2)) (b := θ) one_pos
    (by norm_num) hθ
  simp only [Real.rpow_one, neg_mul] at h
  simp_rw [mul_comm (Real.exp _)]
  rw [h, show (-(1 / 2) + 1 : ℝ) / 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    show (-(-(1 / 2) + 1) / 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hθ.le, ← Real.sqrt_eq_rpow]
  ring

theorem integrable_prod_gradient_heat {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun p : ℝ × Plane => Real.exp (-(θ * p.1)) • ∇ (heat p.1) p.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hm : Measurable fun p : ℝ × Plane => Real.exp (-(θ * p.1)) • ∇ (heat p.1) p.2 :=
    (by fun_prop : Measurable fun p : ℝ × Plane => Real.exp (-(θ * p.1))).smul
      measurable_gradient_heat
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (integrable_gradient_heat ht).smul (Real.exp (-(θ * t)))
  · refine ((integrableOn_exp_mul_rpow_neg_half hθ).const_mul (√Real.pi / 2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp_rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [integral_const_mul, integral_norm_gradient_heat ht]
    ring

theorem ae_ne_zero : ∀ᵐ x : Plane, x ≠ 0 := by simp [ae_iff]

theorem gradient_yukawa_ae {θ : ℝ} (hθ : 0 < θ) : ∇ (yukawa θ) =ᵐ[volume]
    fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) • ∇ (heat t) x :=
  ae_ne_zero.mono fun _ hx => (gradient_yukawa hθ hx).2

theorem integrable_gradient_yukawa {θ : ℝ} (hθ : 0 < θ) : Integrable (∇ (yukawa θ)) :=
  (integrable_prod_gradient_heat hθ).integral_prod_right.congr (gradient_yukawa_ae hθ).symm

theorem integral_norm_gradient_yukawa_le {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, ‖∇ (yukawa θ) x‖ ≤ Real.pi / 2 / √θ := by
  have hi := integrable_prod_gradient_heat hθ
  calc ∫ x, ‖∇ (yukawa θ) x‖
      = ∫ x, ‖∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) • ∇ (heat t) x‖ :=
        integral_congr_ae ((gradient_yukawa_ae hθ).fun_comp norm)
    _ ≤ ∫ x, ∫ t in Ioi (0 : ℝ), ‖Real.exp (-(θ * t)) • ∇ (heat t) x‖ :=
        integral_mono hi.integral_prod_right.norm hi.norm.integral_prod_right
          fun x => norm_integral_le_integral_norm _
    _ = ∫ t in Ioi (0 : ℝ), ∫ x, ‖Real.exp (-(θ * t)) • ∇ (heat t) x‖ :=
        (integral_integral_swap (f := fun t x => ‖Real.exp (-(θ * t)) • ∇ (heat t) x‖)
          hi.norm).symm
    _ = √Real.pi / 2 * ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) * t ^ (-(1 / 2) : ℝ) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        simp_rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [integral_const_mul, integral_norm_gradient_heat ht]
        ring
    _ = Real.pi / 2 / √θ := by
        rw [integral_exp_mul_rpow_neg_half hθ]
        have := Real.mul_self_sqrt Real.pi_pos.le
        field_simp
        linarith

/-! ### The norms -/

theorem memLp_of_le_radial {E : Type*} [NormedAddCommGroup E] {f : Plane → E} {C a c : ℝ}
    {p : ℝ≥0∞} (hf : AEStronglyMeasurable f volume) (hc : 0 < c) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hap : a * p.toReal < 2)
    (hb : ∀ᵐ x, ‖f x‖ ≤ C * (‖x‖ ^ (-a) * Real.exp (-(c * ‖x‖)))) : MemLp f p volume := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← integrable_norm_rpow_iff hf hp0 hp]
  refine ((integrable_norm_rpow_mul_exp hap (mul_pos hc hp')).const_mul (|C| ^ p.toReal)).mono'
    (hf.norm.aemeasurable.pow_const _).aestronglyMeasurable (hb.mono fun x hx => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖f x‖ ≤ |C| * (‖x‖ ^ (-a) * Real.exp (-(c * ‖x‖))) :=
    hx.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  refine (Real.rpow_le_rpow (norm_nonneg _) h1 hp'.le).trans_eq ?_
  rw [Real.mul_rpow (abs_nonneg _) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (norm_nonneg _), ← Real.exp_mul]
  ring_nf

theorem one_add_posLog_le {a s : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 4) (hs : 0 < s) :
    (1 + Real.posLog s⁻¹) * Real.exp (-(s / 2)) ≤
      (1 + 1 / a) * (s ^ (-a) * Real.exp (-(s / 4))) := by
  have h1 : 1 ≤ s ^ (-a) * Real.exp (a * s) := by
    rw [Real.rpow_neg hs.le, ← div_eq_inv_mul, one_le_div (by positivity), mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow hs.le (by linarith [Real.add_one_le_exp s]) ha.le
  have h2 : Real.posLog s⁻¹ ≤ 1 / a * (s ^ (-a) * Real.exp (a * s)) := by
    refine max_le (by positivity) ?_
    have h3 := Real.log_le_rpow_div (x := s⁻¹) (by positivity) ha
    rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le] at h3
    have h4 : 1 ≤ Real.exp (a * s) := Real.one_le_exp (by positivity)
    have h5 : 0 ≤ s ^ (-a) / a := by positivity
    calc _ ≤ s ^ (-a) / a * 1 := by linarith
      _ ≤ s ^ (-a) / a * Real.exp (a * s) := by gcongr
      _ = _ := by ring
  have h6 : Real.exp (a * s) * Real.exp (-(s / 2)) ≤ Real.exp (-(s / 4)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  calc _ ≤ (1 + 1 / a) * (s ^ (-a) * Real.exp (a * s)) * Real.exp (-(s / 2)) := by
        gcongr; linarith
    _ = (1 + 1 / a) * (s ^ (-a) * (Real.exp (a * s) * Real.exp (-(s / 2)))) := by ring
    _ ≤ _ := by gcongr

theorem yukawa_le_rpow {a θ : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 4) (hθ : 0 < θ) {x : Plane}
    (hx : x ≠ 0) : yukawa θ x ≤ (4 * Real.pi)⁻¹ * 28 * (1 + 1 / a) *
      ((√θ * ‖x‖) ^ (-a) * Real.exp (-(√θ * ‖x‖ / 4))) := by
  have hp := Real.pi_pos
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine (yukawa_le hθ hx).trans ?_
  rw [mul_assoc, mul_assoc _ (1 + 1 / a)]
  exact mul_le_mul_of_nonneg_left (one_add_posLog_le ha ha' (by positivity)) (by positivity)

theorem memLp_yukawa {θ : ℝ} (hθ : 0 < θ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    MemLp (yukawa θ) p volume := by
  have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  set a := 1 / (4 * p.toReal) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 4 := by
    rw [ha]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine memLp_of_le_radial (a := a) (c := √θ / 4)
    (C := (4 * Real.pi)⁻¹ * 28 * (1 + 1 / a) * √θ ^ (-a))
    (integrable_yukawa hθ).aestronglyMeasurable (by positivity) (by positivity) hp
    (by rw [ha]; field_simp; norm_num) (ae_ne_zero.mono fun x hx => ?_)
  rw [Real.norm_of_nonneg (yukawa_nonneg θ x)]
  refine (yukawa_le_rpow ha0 ha1 hθ hx).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
  ring_nf

theorem memLp_gradient_yukawa {θ : ℝ} (hθ : 0 < θ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p < 2) :
    MemLp (∇ (yukawa θ)) p volume := by
  have hp' : p ≠ ∞ := (hp.trans (by norm_num)).ne
  have h2 : p.toReal < 2 := by simpa using (ENNReal.toReal_lt_toReal hp' (by norm_num)).2 hp
  obtain ⟨C, _, hC⟩ := exists_iteratedFDeriv_yukawa_le le_rfl
  refine memLp_of_le_radial (a := 1) (c := √θ / 2) (C := C)
    (integrable_gradient_yukawa hθ).aestronglyMeasurable (by positivity) (by positivity) hp'
    (by linarith) (ae_ne_zero.mono fun x hx => ?_)
  rw [Basic.norm_gradient_eq_iteratedFDeriv]
  refine (hC θ x hθ hx).trans_eq ?_
  rw [Real.rpow_neg_one, pow_one]
  ring_nf

/-! ### The Fourier transform -/

theorem integral_heat_mul_cos {t : ℝ} (ht : 0 < t) (q : Plane) :
    ∫ x, heat t x * Real.cos ⟪q, x⟫ = Real.exp (-(t * ‖q‖ ^ 2)) := by
  have hb : 0 < ((4 * t)⁻¹ : ℝ) := by positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Plane)
    (b := (((4 * t)⁻¹ : ℝ) : ℂ)) (by simpa using ht) Complex.I q
  have e1 : ∀ v : Plane, Complex.exp (-(((4 * t)⁻¹ : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
      Complex.I * (⟪q, v⟫ : ℂ)) = (Real.exp (-(4 * t)⁻¹ * ‖v‖ ^ 2) : ℂ) *
        Complex.exp ((⟪q, v⟫ : ℂ) * Complex.I) := by
    intro v
    rw [Complex.exp_add]
    congr 1
    · push_cast; rfl
    · rw [mul_comm]
  have e2 : ∀ v : Plane, Real.exp (-(4 * t)⁻¹ * ‖v‖ ^ 2) * Real.cos ⟪q, v⟫ =
      RCLike.re (Complex.exp (-(((4 * t)⁻¹ : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
      Complex.I * (⟪q, v⟫ : ℂ))) := by
    intro v
    rw [e1, RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hi : Integrable fun v : Plane => Complex.exp (-(((4 * t)⁻¹ : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
      Complex.I * (⟪q, v⟫ : ℂ)) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa using ht) _ _
  rw [heat_eq]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  simp_rw [e2]
  rw [integral_re hi, h]
  have e3 : (((Real.pi : ℂ) / (((4 * t)⁻¹ : ℝ) : ℂ)) ^ ((Module.finrank ℝ Plane : ℂ) / 2) *
      Complex.exp (Complex.I ^ 2 * (‖q‖ : ℂ) ^ 2 / (4 * (((4 * t)⁻¹ : ℝ) : ℂ)))) =
      ((Real.pi * (4 * t) * Real.exp (-(t * ‖q‖ ^ 2)) : ℝ) : ℂ) := by
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    push_cast
    rw [div_self two_ne_zero, Complex.cpow_one, Complex.I_sq]
    congr 1
    · field_simp
    · congr 1; field_simp
  rw [e3, RCLike.re_to_complex, Complex.ofReal_re]
  have := Real.pi_pos.ne'
  field_simp

theorem integral_yukawa_mul_cos {θ : ℝ} (hθ : 0 < θ) (q : Plane) :
    ∫ x, yukawa θ x * Real.cos ⟪q, x⟫ = (θ + ‖q‖ ^ 2)⁻¹ := by
  have hi : Integrable (fun p : ℝ × Plane => Real.exp (-(θ * p.1)) * heat p.1 p.2 *
      Real.cos ⟪q, p.2⟫) ((volume.restrict (Ioi 0)).prod volume) :=
    (integrable_prod_heat hθ).mul_bdd (c := 1)
      (by fun_prop : Continuous fun p : ℝ × Plane => Real.cos ⟪q, p.2⟫).aestronglyMeasurable
      (.of_forall fun p => Real.abs_cos_le_one _)
  unfold yukawa
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap
    (f := fun t x => Real.exp (-(θ * t)) * heat t x * Real.cos ⟪q, x⟫) hi,
    ← integral_exp_neg_mul_Ioi (by positivity)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_heat_mul_cos ht, ← Real.exp_add]
  congr 1; ring

end Kernels

theorem Bg.YukawaBasic.proof : Bg.YukawaBasic.Stmt := fun _ hθ =>
  ⟨fun _ hx => Kernels.yukawa_pos hθ hx, fun x _ => Kernels.yukawa_scale hθ x,
    Kernels.integrable_yukawa hθ,
    Kernels.integral_yukawa hθ, Kernels.integrable_gradient_yukawa hθ,
    Kernels.integral_norm_gradient_yukawa_le hθ, fun _ h1 h2 => Kernels.memLp_yukawa hθ h1 h2,
    fun _ h1 h2 => Kernels.memLp_gradient_yukawa hθ h1 h2, Kernels.integral_yukawa_mul_cos hθ⟩

end PlanarDrift
