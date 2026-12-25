module

public import PlanarDrift.Proofs.Model.Gauge.Duality
public import PlanarDrift.Proofs.Model.Gauge.LocalMean
public import PlanarDrift.Proofs.Model.Gauge.LocalWeight
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! The gradient of `P_r f` in `L¹` with an exponential weight, for the indicator `f` of a small
disk (for `Gauge.Local`, §5.2). It takes the place of the integrability of `∇_x G(x,y)`. With
`Λ = r⁻² + 16η²` one has `∇u = ∇(Λ-Δ)⁻¹(r⁻²f + 16η²u - ηb·∇u)`, and the last term is absorbed. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.GaugeLemmas

variable {η r : ℝ} {b : Plane → Plane}

/-- The weight `e^{κ|z-x|/r}`. -/
@[expose] noncomputable def wt (κ r : ℝ) (x z : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (κ * ‖z - x‖ / r))

theorem measurable_wt (κ r : ℝ) (x : Plane) : Measurable (wt κ r x) := by
  unfold wt; fun_prop

/-- Integrals of kernels with weights. -/
theorem lintegral_kernel_weight {k : Plane → Plane → ℝ≥0∞} {W : Plane → Plane → ℝ≥0∞}
    {g E : Plane → ℝ≥0∞} {N : ℝ≥0∞} (hk : Measurable (Function.uncurry k)) (hg : AEMeasurable g)
    (hE : Measurable E) (hW : ∀ z y, E z ≤ W z y * E y) (hN : ∀ y, ∫⁻ z, k z y * W z y ≤ N)
    (hWm : Measurable (Function.uncurry W)) :
    ∫⁻ z, (∫⁻ y, k z y * g y) * E z ≤ N * ∫⁻ y, g y * E y := by
  have m1 : AEMeasurable (Function.uncurry fun z y => k z y * W z y * (g y * E y))
      (volume.prod volume) :=
    (hk.mul hWm).aemeasurable.mul (hg.mul hE.aemeasurable).comp_snd
  calc _ ≤ ∫⁻ z, ∫⁻ y, k z y * W z y * (g y * E y) := by
        refine lintegral_mono fun z => ?_
        have m2 : AEMeasurable fun y => k z y * g y := hk.of_uncurry_left.aemeasurable.mul hg
        rw [← lintegral_mul_const'' _ m2]
        refine lintegral_mono fun y => ?_
        calc _ ≤ k z y * g y * (W z y * E y) := mul_le_mul_right (hW z y) _
          _ = _ := by ring
    _ = ∫⁻ y, ∫⁻ z, k z y * W z y * (g y * E y) := lintegral_lintegral_swap m1
    _ ≤ ∫⁻ y, N * (g y * E y) := by
        refine lintegral_mono fun y => ?_
        have m2 : Measurable fun z => k z y * W z y := hk.of_uncurry_right.mul hWm.of_uncurry_right
        rw [lintegral_mul_const _ m2]
        exact mul_le_mul_left (hN y) _
    _ = _ := lintegral_const_mul'' _ (hg.mul hE.aemeasurable)

theorem wt_le {κ κ' : ℝ} (hκ : 0 ≤ κ) (h : κ ≤ κ') (hr : 0 < r) (x z y : Plane) :
    wt κ r x z ≤ wt κ' r y z * wt κ r x y := by
  rw [wt, wt, wt, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hr.le
  have h1 : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := norm_sub_le_norm_sub_add_norm_sub z y x
  calc _ ≤ κ * (‖z - y‖ + ‖y - x‖) := mul_le_mul_of_nonneg_left h1 hκ
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right h (norm_nonneg _)) le_rfl

/-- The solution at the length `r` through the kernel of `(Λ-Δ)⁻¹`. -/
theorem eq_conv (hU : Resolvent.Unique.Stmt) (hC : Bg.YukawaConv.Stmt)
    (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {u f : Plane → ℝ}
    {M M' B : ℝ} (hu : ContDiff ℝ 1 u) (hM : ∀ x, |u x| ≤ M ∧ ‖∇ u x‖ ≤ M')
    (hf : AEStronglyMeasurable f volume) (hB : ∀ᵐ x, |f x| ≤ B)
    (hw : IsWeakDriftSol univ η b (r ^ 2)⁻¹ (fun x => (r ^ 2)⁻¹ * f x) u (∇ u)) :
    ∃ B', AEStronglyMeasurable (fun x => (r ^ 2)⁻¹ * f x + 16 * η ^ 2 * u x -
        η * ⟪b x, ∇ u x⟫) volume ∧
      (∀ᵐ x, |(r ^ 2)⁻¹ * f x + 16 * η ^ 2 * u x - η * ⟪b x, ∇ u x⟫| ≤ B') ∧
      u = conv (baseMass η r) fun x => (r ^ 2)⁻¹ * f x + 16 * η ^ 2 * u x - η * ⟪b x, ∇ u x⟫ := by
  set Λ := baseMass η r with hΛd
  have hΛ : 0 < Λ := baseMass_pos hr
  set h := fun x => (r ^ 2)⁻¹ * f x + 16 * η ^ 2 * u x - η * ⟪b x, ∇ u x⟫ with hh
  have mh : AEStronglyMeasurable h volume :=
    ((hf.const_mul _).add (hu.continuous.aestronglyMeasurable.const_mul _)).sub
      ((hb.aestronglyMeasurable.inner
          (Basic.continuous_gradient hu).aestronglyMeasurable).const_mul _)
  set B' := (r ^ 2)⁻¹ * B + 16 * η ^ 2 * M + |η| * M' with hB'
  have hr2 : 0 ≤ (r ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg r)
  have h16 : 0 ≤ 16 * η ^ 2 := mul_nonneg (by norm_num) (sq_nonneg η)
  have bh : ∀ᵐ x, |h x| ≤ B' := by
    filter_upwards [hB] with x hx
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg hr2]; exact mul_le_mul_of_nonneg_left hx hr2
    · rw [abs_mul, abs_of_nonneg h16]; exact mul_le_mul_of_nonneg_left (hM x).1 h16
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_real_inner_le_norm _ _).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb1 x)).trans (hM x).2
  refine ⟨B', mh, bh, ?_⟩
  have hv := contDiff_conv hC hΛ mh bh
  have hs : 0 < √Λ := Real.sqrt_pos.2 hΛ
  have hr0 : (((√Λ)⁻¹) ^ 2)⁻¹ = Λ := by rw [inv_pow, inv_inv, Real.sq_sqrt hΛ.le]
  refine eq_of_weak (η := 0) (r := (√Λ)⁻¹) (g := h) (M := max M (B' / Λ)) hU le_rfl
    (by positivity) hb hb1 hu hv (fun x => ⟨(hM x).1.trans (le_max_left _ _),
      (abs_conv_le hC hΛ mh bh x).trans (le_max_right _ _)⟩) (fun φ hφ => ?_) fun φ hφ => ?_
  · have e1 := hw φ hφ
    rw [weak_split hb hb1 hu hφ] at e1 ⊢
    obtain ⟨-, i2, i3⟩ := integrable_weak hb hb1 hu hφ
    have i4 := integrable_mul_test hf hB hφ
    rw [hr0, Measure.restrict_univ]
    rw [Measure.restrict_univ] at e1
    have e2 : ∫ x, h x * φ x = (∫ x, (r ^ 2)⁻¹ * f x * φ x) + 16 * η ^ 2 * (∫ x, u x * φ x) +
        -(η * ∫ x, ⟪b x, ∇ u x⟫ * φ x) := by
      have i5 : Integrable fun x => (r ^ 2)⁻¹ * f x * φ x := by
        simpa only [mul_assoc] using i4.const_mul (r ^ 2)⁻¹
      have i6 : Integrable fun x => -(η * (⟪b x, ∇ u x⟫ * φ x)) := (i2.const_mul η).neg
      rw [← integral_const_mul, ← integral_const_mul, ← integral_neg,
        ← integral_add₃ i5 (i3.const_mul _) i6]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hh]
      ring
    rw [e2]
    have e3 : Λ * ∫ x, u x * φ x = (r ^ 2)⁻¹ * (∫ x, u x * φ x) +
        16 * η ^ 2 * ∫ x, u x * φ x := by rw [hΛd, baseMass]; ring
    linear_combination e1 + e3
  · rw [weak_split hb hb1 hv hφ, hr0, Measure.restrict_univ, conv_weak hC hΛ mh bh hφ]
    ring

/-- The gradient of `P_r 1_{B_s(x)}` with a weight. -/
theorem exists_grad_L1 (hK : Resolvent.Kernel.Stmt) (hS : Resolvent.Solves.Stmt)
    (hU : Resolvent.Unique.Stmt) (hY : Bg.YukawaBasic.Stmt) (hC : Bg.YukawaConv.Stmt)
    (hD : Bg.YukawaDeriv.Stmt) (A : ℝ) : ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧
    ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    ∀ (x : Plane) (s : ℝ), 0 < s →
      ∫⁻ z, ‖∇ (resolventMean η b r ((Metric.ball x s).indicator fun _ => (1 : ℝ))) z‖ₑ *
          wt κ r x z ≤
        ENNReal.ofReal (C / r * (Real.exp (κ * s / r) * volume.real (Metric.ball x s))) := by
  obtain ⟨κ₀, hκ₀, -, hN⟩ := exists_grad_weight hY hD
  obtain ⟨C₁, c₁, hC₁, hc₁, hK'⟩ := exists_lawKer_weight hK A
  obtain ⟨C₂, c₂, hC₂, hc₂, hS'⟩ := exists_solves hS A
  set κ := min κ₀ (min c₁ (c₂ / 2)) with hκd
  have hκ : 0 < κ := by positivity
  have hκ0 : κ ≤ κ₀ := min_le_left _ _
  have hκ1 : κ ≤ c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ c₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨4 * (1 + 16 * A ^ 2 * C₁), κ, by positivity, hκ,
    fun η r b hη hr hA hb hb1 x s hs => ?_⟩
  set f : Plane → ℝ := (Metric.ball x s).indicator fun _ => 1 with hf
  have mf : Measurable f := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have bf : ∀ y, |f y| ≤ 1 := fun y => by
    by_cases hy : y ∈ Metric.ball x s <;> simp [hf, hy]
  obtain ⟨u1, u2, u3, u4, u5⟩ := hS' η r b hη hr hA hb hb1 f 1 mf.aestronglyMeasurable
    (.of_forall bf)
  obtain ⟨hKm, hK1, -⟩ := hK' η r b hη hr hA hb hb1
  set u := resolventMean η b r f with hu
  obtain ⟨B', mh, bh, hconv⟩ := eq_conv hU hC hr hb hb1 u1 u2 mf.aestronglyMeasurable
    (.of_forall bf) u4
  let h : Plane → ℝ := fun x => (r ^ 2)⁻¹ * f x + 16 * η ^ 2 * u x - η * ⟪b x, ∇ u x⟫
  set Λ := baseMass η r with hΛd
  have hΛ : 0 < Λ := baseMass_pos hr
  have hs0 : 0 < √Λ := Real.sqrt_pos.2 hΛ
  have hrΛ : 1 / r ≤ √Λ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [hΛd, baseMass, one_div, inv_pow]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg η))
  have hηΛ : 4 * η ≤ √Λ := Real.le_sqrt_of_sq_le (by
    rw [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
    exact le_baseMass η r)
  set X := ∫⁻ z, ‖∇ u z‖ₑ * wt κ r x z with hX
  set I := ∫⁻ z, ‖f z‖ₑ * wt κ r x z with hI
  have mE := measurable_wt κ r x
  have mgY : Measurable (∇ (yukawa Λ)) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.measurable.comp (measurable_fderiv ℝ _)
  -- the bound of the gradient by the source
  have h1 : X ≤ ENNReal.ofReal (2 / √Λ) * ∫⁻ y, ‖h y‖ₑ * wt κ r x y := by
    refine (lintegral_mono (g := fun z => (∫⁻ y, ‖∇ (yukawa Λ) (z - y)‖ₑ * ‖h y‖ₑ) * wt κ r x z)
      fun z => mul_le_mul_left ?_ _).trans
      (lintegral_kernel_weight (W := fun z y => ENNReal.ofReal (Real.exp (κ₀ * √Λ * ‖z - y‖)))
        (mgY.comp (measurable_fst.sub measurable_snd)).enorm mh.enorm mE (fun z y => ?_)
        (fun y => ?_) (by unfold Function.uncurry; fun_prop))
    · rw [hconv, gradient_conv hC hΛ mh bh]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      refine lintegral_congr fun y => ?_
      rw [enorm_smul, mul_comm]
    · refine (wt_le hκ.le le_rfl hr x z y).trans (mul_le_mul_left ?_ _)
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      calc _ = κ * (1 / r) * ‖z - y‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hκ0 hrΛ (one_div_nonneg.2 hr.le)
            (hκ.le.trans hκ0)) (norm_nonneg _)
    · rw [lintegral_sub_right_eq_self
        (fun v => ‖∇ (yukawa Λ) v‖ₑ * ENNReal.ofReal (Real.exp (κ₀ * √Λ * ‖v‖))) y]
      exact hN Λ hΛ
  have h2 : ∫⁻ z, ‖u z‖ₑ * wt κ r x z ≤ ENNReal.ofReal C₁ * I := by
    refine (lintegral_mono (g := fun z => (∫⁻ y, lawKer η b r z y * ‖f y‖ₑ) * wt κ r x z)
      fun z => mul_le_mul_left ?_ _).trans
      (lintegral_kernel_weight (W := fun z y => wt c₁ r y z) hKm mf.enorm.aemeasurable mE
        (fun z y => wt_le hκ.le hκ1 hr x z y) hK1
        (by unfold Function.uncurry wt; fun_prop))
    rw [← lintegral_law hK hη hr hb hb1 mf.enorm.aemeasurable]
    exact enorm_integral_le_lintegral_enorm _
  have h3 : ∫⁻ y, ‖h y‖ₑ * wt κ r x y ≤ ENNReal.ofReal (r ^ 2)⁻¹ * I +
      ENNReal.ofReal (16 * η ^ 2) * (ENNReal.ofReal C₁ * I) + ENNReal.ofReal η * X := by
    have hgm : Measurable fun y => ‖∇ u y‖ₑ := (Basic.continuous_gradient u1).measurable.enorm
    have hum : Measurable fun y => ‖u y‖ₑ := u1.continuous.measurable.enorm
    calc _ ≤ ∫⁻ y, (ENNReal.ofReal (r ^ 2)⁻¹ * (‖f y‖ₑ * wt κ r x y) +
          ENNReal.ofReal (16 * η ^ 2) * (‖u y‖ₑ * wt κ r x y) +
          ENNReal.ofReal η * (‖∇ u y‖ₑ * wt κ r x y)) := by
          refine lintegral_mono fun y => ?_
          have : ‖h y‖ₑ ≤ ENNReal.ofReal (r ^ 2)⁻¹ * ‖f y‖ₑ + ENNReal.ofReal (16 * η ^ 2) * ‖u y‖ₑ +
              ENNReal.ofReal η * ‖∇ u y‖ₑ := by
            refine (enorm_sub_le).trans (add_le_add ((enorm_add_le _ _).trans
              (add_le_add ?_ ?_)) ?_)
            · rw [enorm_mul, Real.enorm_of_nonneg (by positivity)]
            · rw [enorm_mul, Real.enorm_of_nonneg (by positivity)]
            · rw [enorm_mul, Real.enorm_of_nonneg hη]
              refine mul_le_mul_right ?_ _
              rw [← ofReal_norm, ← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans ?_)
              exact mul_le_of_le_one_left (norm_nonneg _) (hb1 y)
          refine (mul_le_mul_left this _).trans_eq (by ring)
      _ = ENNReal.ofReal (r ^ 2)⁻¹ * I + ENNReal.ofReal (16 * η ^ 2) *
          (∫⁻ y, ‖u y‖ₑ * wt κ r x y) + ENNReal.ofReal η * X := by
          have m3 : Measurable fun y => ENNReal.ofReal η * (‖∇ u y‖ₑ * wt κ r x y) :=
            (hgm.mul mE).const_mul _
          have m4 : Measurable fun y => ENNReal.ofReal (16 * η ^ 2) * (‖u y‖ₑ * wt κ r x y) :=
            (hum.mul mE).const_mul _
          rw [lintegral_add_right _ m3, lintegral_add_right _ m4,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul_right h2 _)) le_rfl
  -- the bound of the source
  have h4 : I ≤ ENNReal.ofReal (Real.exp (κ * s / r) * volume.real (Metric.ball x s)) := by
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), measureReal_def,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne,
      ← setLIntegral_const, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ Metric.ball x s
    · simp only [hf, indicator_of_mem hz, enorm_one, one_mul]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have : ‖z - x‖ ≤ s := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hz).le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hκ.le) hr.le
    · simp [hf, hz]
  -- the integral is finite
  have h5 : X ≠ ∞ := by
    have hc : 0 < c₂ / 2 / r := by positivity
    refine ne_top_of_le_ne_top (b := ∫⁻ z, ENNReal.ofReal (C₂ / r * Real.exp (c₂ * s / r)) *
      ENNReal.ofReal (profile (c₂ / 2 / r) 0 (z - x))) ?_ (lintegral_mono fun z => ?_)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self
        (fun v => ENNReal.ofReal (profile (c₂ / 2 / r) 0 v)) x, lintegral_profile hc le_rfl]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · have h6 := (u5 z (Real.exp (c₂ * s / r) * Real.exp (-(c₂ * ‖z - x‖ / r)))
        (.of_forall fun y => ?_)).2
      · have hC₂r : 0 ≤ C₂ / r := div_nonneg hC₂ hr.le
        rw [← ofReal_norm, wt, ← ENNReal.ofReal_mul (norm_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg hC₂r (Real.exp_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [profile, zero_div, add_zero, one_mul]
        refine (mul_le_mul_of_nonneg_right h6 (Real.exp_nonneg _)).trans ?_
        rw [← mul_assoc, mul_assoc (C₂ / r * _), ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (mul_nonneg hC₂r (Real.exp_nonneg _))
        have : κ * ‖z - x‖ / r ≤ c₂ / 2 * ‖z - x‖ / r :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ2 (norm_nonneg _)) hr.le
        have e : c₂ / 2 / r * ‖z - x‖ = c₂ * ‖z - x‖ / r - c₂ / 2 * ‖z - x‖ / r := by ring
        rw [e]
        linear_combination this
      · by_cases hy : y ∈ Metric.ball x s
        · simp only [hf, indicator_of_mem hy, abs_one]
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.one_le_exp ?_
          have h7 : ‖z - x‖ ≤ ‖y - z‖ + s := by
            have h8 := norm_sub_le_norm_sub_add_norm_sub z y x
            have h9 : ‖y - x‖ ≤ s := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hy).le
            rw [norm_sub_rev z y] at h8
            linarith only [h8, h9]
          have : 0 ≤ c₂ * (‖y - z‖ + s - ‖z - x‖) / r :=
            div_nonneg (mul_nonneg hc₂.le (sub_nonneg.2 h7)) hr.le
          refine this.trans_eq ?_
          ring
        · simp only [hf, indicator_of_notMem hy, abs_zero]
          positivity
  -- conclusion
  set i := Real.exp (κ * s / r) * volume.real (Metric.ball x s) with hi
  have hi0 : 0 ≤ i := mul_nonneg (Real.exp_nonneg _) measureReal_nonneg
  have hX0 : 0 ≤ X.toReal := ENNReal.toReal_nonneg
  have hr2 : 0 ≤ (r ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg r)
  have h16 : 0 ≤ 16 * η ^ 2 := mul_nonneg (by norm_num) (sq_nonneg η)
  have hi1 : 0 ≤ (r ^ 2)⁻¹ * i := mul_nonneg hr2 hi0
  have hi2 : 0 ≤ 16 * η ^ 2 * (C₁ * i) := mul_nonneg h16 (mul_nonneg hC₁.le hi0)
  have hi3 : 0 ≤ η * X.toReal := mul_nonneg hη hX0
  have h2Λ : 0 ≤ 2 / √Λ := div_nonneg zero_le_two hs0.le
  have h6 : X ≤ ENNReal.ofReal (2 / √Λ * ((r ^ 2)⁻¹ * i + 16 * η ^ 2 * (C₁ * i) +
      η * X.toReal)) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul h2Λ]
    refine mul_le_mul_right (h3.trans ?_) _
    have e1 : ENNReal.ofReal ((r ^ 2)⁻¹ * i) = ENNReal.ofReal (r ^ 2)⁻¹ * ENNReal.ofReal i :=
      ENNReal.ofReal_mul hr2
    have e2 : ENNReal.ofReal (16 * η ^ 2 * (C₁ * i)) =
        ENNReal.ofReal (16 * η ^ 2) * (ENNReal.ofReal C₁ * ENNReal.ofReal i) := by
      rw [ENNReal.ofReal_mul (p := 16 * η ^ 2) h16, ENNReal.ofReal_mul hC₁.le]
    have e3 : ENNReal.ofReal (η * X.toReal) = ENNReal.ofReal η * X := by
      rw [ENNReal.ofReal_mul hη, ENNReal.ofReal_toReal h5]
    rw [ENNReal.ofReal_add (add_nonneg hi1 hi2) hi3, ENNReal.ofReal_add hi1 hi2, e1, e2, e3]
    exact add_le_add (add_le_add (mul_le_mul_right h4 _)
      (mul_le_mul_right (mul_le_mul_right h4 _) _)) le_rfl
  have h7 := ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg h2Λ (add_nonneg (add_nonneg hi1 hi2) hi3)) h6
  rw [← ENNReal.ofReal_toReal h5]
  refine ENNReal.ofReal_le_ofReal ?_
  have h8 : 2 / √Λ * (η * X.toReal) ≤ X.toReal / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs0]
    linear_combination (1 / 2 : ℝ) * mul_le_mul_of_nonneg_right hηΛ hX0
  have h9 : 1 / √Λ ≤ r := by
    rw [div_le_iff₀ hs0]
    have := mul_le_mul_of_nonneg_left hrΛ hr.le
    rwa [mul_one_div_cancel hr.ne'] at this
  have h10 : X.toReal ≤ 4 * (1 / √Λ) * ((r ^ 2)⁻¹ * i + 16 * η ^ 2 * (C₁ * i)) := by
    have e : 2 / √Λ * ((r ^ 2)⁻¹ * i + 16 * η ^ 2 * (C₁ * i) + η * X.toReal) =
      2 * (1 / √Λ) * ((r ^ 2)⁻¹ * i + 16 * η ^ 2 * (C₁ * i)) + 2 / √Λ * (η * X.toReal) := by ring
    rw [e] at h7
    linear_combination 2 * h7 + 2 * h8
  refine h10.trans ?_
  have h11 : (η * r) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (mul_nonneg hη hr.le) hA 2
  calc _ ≤ 4 * r * ((r ^ 2)⁻¹ * i + 16 * η ^ 2 * (C₁ * i)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 zero_le_four)
          (add_nonneg hi1 hi2)
    _ = 4 * (1 + 16 * (η * r) ^ 2 * C₁) / r * i := by
        rw [div_mul_eq_mul_div, eq_div_iff hr.ne']
        have e : (r ^ 2)⁻¹ * r ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')
        linear_combination (4 * i) * e
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h11 (by norm_num)) hC₁.le)) zero_le_four) hr.le) hi0

end PlanarDrift.GaugeLemmas
