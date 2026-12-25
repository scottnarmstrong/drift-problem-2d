module

public import PlanarDrift.Proofs.Bg.Kernels.YukawaBasic
public import PlanarDrift.Proofs.Bg.Mean.Exchange
public import PlanarDrift.Proofs.Model.SetupExchange
public import PlanarDrift.Proofs.Model.SetupIndep
public import PlanarDrift.Proofs.Model.SetupResolvent
import PlanarDrift.Proofs.Model.Gauge.Weights

/-! For `Flow.LengthOne.Stmt` (`u.s7.lengthone`, §7.8): integrals of covariances of bounded
functions `X b y` of the drift and a point which commute with shifts and which depend on the drift
outside `B_m(y)` only through a term `K e^{-cm}`. They are bounded by a constant times `K²`, and the
convolution with the kernel of `(1-Δ)⁻¹`, whose integral is one, does not change them. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowOne

/-- Bounded functions of the drift and a point, local up to exponentially small terms. -/
structure LocalField (K c : ℝ) (X : Drift → Plane → ℝ) : Prop where
  measurable : Measurable fun q : Drift × Plane => X q.1 q.2
  bound : ∀ b y, |X b y| ≤ K
  loc : ∀ b y m, 0 ≤ m → |X b y - X (Drift.cut (Metric.ball y m) b) y| ≤ K * Real.exp (-(c * m))
  shift : ∀ z b y, X (Drift.shift z b) y = X b (y + z)

/-- `∫_{ℝ²} ∫_{[0,1)²} cov[X(y), Y(y+z)] dy dz`. -/
@[expose] noncomputable def covInt (μ : Measure Drift) (X Y : Drift → Plane → ℝ) : ℝ :=
  ∫ z, ∫ y in unitCell, cov[fun b => X b y, fun b => Y b (y + z); μ]

namespace LocalField

variable {K c : ℝ} {X Y : Drift → Plane → ℝ} {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ}

theorem nonneg (hX : LocalField K c X) : 0 ≤ K := (abs_nonneg _).trans (hX.bound 0 0)

theorem measurable_at (hX : LocalField K c X) (y : Plane) : Measurable fun b => X b y :=
  hX.measurable.comp measurable_prodMk_right

theorem memLp (hX : LocalField K c X) (y : Plane) : MemLp (fun b => X b y) 2 μ :=
  MemLp.of_bound (hX.measurable_at y).aestronglyMeasurable K (.of_forall fun b => hX.bound b y)

/-- `X - η Y` for `0 ≤ η ≤ 1`. -/
theorem sub_mul (hX : LocalField K c X) (hY : LocalField K c Y) {η : ℝ} (h0 : 0 ≤ η)
    (h1 : η ≤ 1) : LocalField (2 * K) c fun b y => X b y - η * Y b y where
  measurable := hX.measurable.sub (hY.measurable.const_mul η)
  bound b y := by
    have h2 := hX.bound b y
    have h3 : |η * Y b y| ≤ 1 * K := by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul h1 (hY.bound b y) (abs_nonneg _) zero_le_one
    linarith [abs_sub (X b y) (η * Y b y)]
  loc b y m hm := by
    have h2 := hX.loc b y m hm
    set b' := Drift.cut (Metric.ball y m) b
    have h3 : |η * (Y b y - Y b' y)| ≤ 1 * (K * Real.exp (-(c * m))) := by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul h1 (hY.loc b y m hm) (abs_nonneg _) zero_le_one
    have h4 := abs_sub (X b y - X b' y) (η * (Y b y - Y b' y))
    calc _ = |X b y - X b' y - η * (Y b y - Y b' y)| := by congr 1; ring
      _ ≤ _ := by linarith
  shift z b y := by rw [hX.shift, hY.shift]

theorem abs_cov_le (hμ : IsDriftLaw μ Q) (hc : 0 ≤ c) (hX : LocalField K c X)
    (hY : LocalField K c Y) (y y' : Plane) :
    |cov[fun b => X b y, fun b => Y b y'; μ]| ≤
      8 * K ^ 2 * Real.exp (c / 2) * Real.exp (-(c / 2 * ‖y - y'‖)) := by
  refine (Drift.CovDecay.proof μ Q hμ (fun b => X b y) (fun b => Y b y') y y' K K c hX.nonneg hc
    (hX.measurable_at y) (hY.measurable_at y') (fun b => ⟨hX.bound b y, hY.bound b y'⟩)
    fun m hm b => ⟨hX.loc b y m hm, hY.loc b y' m hm⟩).trans (le_of_eq ?_)
  rw [mul_assoc (8 * K ^ 2), ← Real.exp_add, dist_eq_norm,
    show c / 2 + -(c / 2 * ‖y - y'‖) = -(c * (‖y - y'‖ - 1) / 2) by ring]
  ring

omit [IsProbabilityMeasure μ] in
theorem cov_shift (hμ : IsDriftLaw μ Q) (hX : LocalField K c X) (hY : LocalField K c Y)
    (k : Fin 2 → ℤ) (y y' : Plane) :
    cov[fun b => X b (y + latticePoint k), fun b => Y b (y' + latticePoint k); μ] =
      cov[fun b => X b y, fun b => Y b y'; μ] := by
  have h := covariance_map_fun (μ := μ) (hX.measurable_at y).aestronglyMeasurable
    (hY.measurable_at y').aestronglyMeasurable
    (Drift.continuous_shift (latticePoint k)).measurable.aemeasurable
  rw [hμ.stationary k] at h
  simp only [hX.shift, hY.shift] at h
  exact h.symm

theorem measurable_cov (hX : LocalField K c X) (hY : LocalField K c Y) :
    Measurable fun q : Plane × Plane => cov[fun b => X b q.2, fun b => Y b (q.2 + q.1); μ] := by
  have a1 : Measurable fun p : Drift × Plane × Plane => X p.1 p.2.2 :=
    hX.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have a2 : Measurable fun p : Drift × Plane × Plane => Y p.1 (p.2.2 + p.2.1) :=
    hY.measurable.comp (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).add
      (measurable_fst.comp measurable_snd)))
  have e₁ := (a1.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have e₂ := (a2.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  exact (((a1.sub (e₁.comp measurable_snd)).mul
    (a2.sub (e₂.comp measurable_snd))).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable

/-- The integral of the covariances converges absolutely. -/
theorem integrable_cov (hμ : IsDriftLaw μ Q) (hc : 0 < c) (hX : LocalField K c X)
    (hY : LocalField K c Y) : Integrable
      (fun q : Plane × Plane => cov[fun b => X b q.2, fun b => Y b (q.2 + q.1); μ])
      (volume.prod (volume.restrict unitCell)) := by
  have : IsFiniteMeasure ((volume : Measure Plane).restrict unitCell) :=
    ⟨by
      have h := BgMean.volume_real_unitCell
      rw [Measure.restrict_apply_univ, lt_top_iff_ne_top]
      intro h2
      simp [Measure.real, h2] at h⟩
  have h1 := ((GaugeLemmas.integrable_exp (half_pos hc)).const_mul
    (8 * K ^ 2 * Real.exp (c / 2))).mul_prod
      (integrable_const (1 : ℝ) (μ := (volume : Measure Plane).restrict unitCell))
  refine h1.mono' (measurable_cov hX hY).aestronglyMeasurable (.of_forall fun q => ?_)
  refine (abs_cov_le hμ hc.le hX hY q.2 (q.2 + q.1)).trans (le_of_eq ?_)
  rw [show q.2 - (q.2 + q.1) = -q.1 by abel, norm_neg, mul_one]

/-- The integral of the covariances is bounded. -/
theorem abs_covInt_le (hμ : IsDriftLaw μ Q) (hc : 0 < c) (hX : LocalField K c X)
    (hY : LocalField K c Y) : |covInt μ X Y| ≤
      ∫ z : Plane, 8 * K ^ 2 * Real.exp (c / 2) * Real.exp (-(c / 2 * ‖z‖)) := by
  have h1 := (GaugeLemmas.integrable_exp (half_pos hc)).const_mul (8 * K ^ 2 * Real.exp (c / 2))
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le h1 (.of_forall fun z => ?_)
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure Plane)) (s := unitCell)
    (f := fun y => cov[fun b => X b y, fun b => Y b (y + z); μ])
    (C := 8 * K ^ 2 * Real.exp (c / 2) * Real.exp (-(c / 2 * ‖z‖))) (by
      rw [lt_top_iff_ne_top]
      intro h2
      have h := BgMean.volume_real_unitCell
      simp [Measure.real, h2] at h) (fun y _ => by
      refine (abs_cov_le hμ hc.le hX hY y (y + z)).trans (le_of_eq ?_)
      rw [show y - (y + z) = -z by abel, norm_neg])
  rwa [BgMean.volume_real_unitCell, mul_one] at h2

/-- The expansion of the covariances of `X - η Y`. -/
theorem covInt_sub_mul (hμ : IsDriftLaw μ Q) (hc : 0 < c) (hX : LocalField K c X)
    (hY : LocalField K c Y) (η : ℝ) :
    covInt μ (fun b y => X b y - η * Y b y) (fun b y => X b y - η * Y b y) =
      covInt μ X X - η * covInt μ X Y - η * covInt μ Y X + η ^ 2 * covInt μ Y Y := by
  have iXX := integrable_cov hμ hc hX hX
  have iXY := (integrable_cov hμ hc hX hY).const_mul η
  have iYX := (integrable_cov hμ hc hY hX).const_mul η
  have iYY := (integrable_cov hμ hc hY hY).const_mul (η ^ 2)
  have e (y y' : Plane) : cov[fun b => X b y - η * Y b y, fun b => X b y' - η * Y b y'; μ] =
      cov[fun b => X b y, fun b => X b y'; μ] - η * cov[fun b => X b y, fun b => Y b y'; μ] -
        η * cov[fun b => Y b y, fun b => X b y'; μ] +
        η ^ 2 * cov[fun b => Y b y, fun b => Y b y'; μ] := by
    have mX (y : Plane) := hX.memLp (μ := μ) y
    have mY (y : Plane) := (hY.memLp (μ := μ) y).const_mul η
    have mZ : MemLp (fun b => X b y' - η * Y b y') 2 μ := (mX y').sub (mY y')
    rw [covariance_fun_sub_left (mX y) (mY y) mZ,
      covariance_fun_sub_right (mX y) (mX y') (mY y'),
      covariance_fun_sub_right (mY y) (mX y') (mY y')]
    simp only [covariance_const_mul_left, covariance_const_mul_right]
    ring
  have p (X' Y' : Drift → Plane → ℝ) (h : Integrable (fun q : Plane × Plane =>
      cov[fun b => X' b q.2, fun b => Y' b (q.2 + q.1); μ])
      (volume.prod (volume.restrict unitCell))) : covInt μ X' Y' =
        ∫ q, cov[fun b => X' b q.2, fun b => Y' b (q.2 + q.1); μ]
          ∂(volume.prod (volume.restrict unitCell)) := (integral_prod _ h).symm
  have i2 : Integrable (fun q : Plane × Plane =>
      cov[fun b => X b q.2, fun b => X b (q.2 + q.1); μ] -
      η * cov[fun b => X b q.2, fun b => Y b (q.2 + q.1); μ])
      (volume.prod (volume.restrict unitCell)) := iXX.sub iXY
  have i3 : Integrable (fun q : Plane × Plane =>
      cov[fun b => X b q.2, fun b => X b (q.2 + q.1); μ] -
      η * cov[fun b => X b q.2, fun b => Y b (q.2 + q.1); μ] -
      η * cov[fun b => Y b q.2, fun b => X b (q.2 + q.1); μ])
      (volume.prod (volume.restrict unitCell)) := i2.sub iYX
  have i4 := i3.add iYY
  rw [p _ _ iXX, p _ _ (integrable_cov hμ hc hX hY), p _ _ (integrable_cov hμ hc hY hX),
    p _ _ (integrable_cov hμ hc hY hY), p _ _ (i4.congr (.of_forall fun q => by
      simp only [Pi.add_apply, e])),
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub iXX iXY,
    ← integral_sub i2 iYX, ← integral_add i3 iYY]
  exact integral_congr_ae (.of_forall fun q => e _ _)

private theorem lintegral_yukawa_ne_top :
    ∫⁻ x : Plane, ENNReal.ofReal (yukawa 1 x) ≠ ∞ := by
  have h := (Bg.YukawaBasic.proof 1 one_pos).2.2.1.hasFiniteIntegral
  simp only [HasFiniteIntegral, Real.enorm_of_nonneg (Kernels.yukawa_nonneg 1 _)] at h
  exact h.ne

/-- The kernel of `(1-Δ)⁻¹` "does not change the integral of a covariance", §7.8. -/
theorem covInt_conv (hμ : IsDriftLaw μ Q) (hc : 0 < c) (hX : LocalField K c X) :
    covInt μ (fun b x => ∫ y, yukawa 1 (x - y) * X b y)
      (fun b x => ∫ y, yukawa 1 (x - y) * X b y) = covInt μ X X := by
  obtain ⟨-, -, iG, G1, -⟩ := Bg.YukawaBasic.proof 1 one_pos
  rw [inv_one] at G1
  set g : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (yukawa 1 x)
  have mG : Measurable (yukawa 1) := by
    unfold yukawa heat
    exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun p : Plane × ℝ => Real.exp (-(1 * p.2)) *
        ((4 * Real.pi * p.2)⁻¹ * Real.exp (-(‖p.1‖ ^ 2 / (4 * p.2)))))
      (by fun_prop : Measurable _).stronglyMeasurable).measurable
  have mg : Measurable g := mG.ennreal_ofReal
  have hG : ∫⁻ x, g x ≠ ∞ := lintegral_yukawa_ne_top
  have bd (b : Drift) (x y : Plane) : ‖yukawa 1 (x - y) * X b y‖ₑ ≤
      g (x - y) * ENNReal.ofReal K := by
    rw [enorm_mul, Real.enorm_of_nonneg (Kernels.yukawa_nonneg 1 _)]
    gcongr
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hX.bound b y)
  have hm : Measurable (Function.uncurry fun (b : Drift) (q : Plane × Plane) =>
      yukawa 1 (q.1 - q.2) * X b q.2) :=
    (mG.comp ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd))).mul
      (hX.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  set E : Plane → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (8 * K ^ 2 * Real.exp (c / 2) * Real.exp (-(c / 2 * ‖z‖)))
  have mE : Measurable E := by fun_prop
  have hE : ∫⁻ z, E z ≠ ∞ :=
    (Integrable.lintegral_lt_top
      ((GaugeLemmas.integrable_exp (half_pos hc)).const_mul _)).ne
  have cv (x y x' y' : Plane) : cov[fun b => yukawa 1 (x - y) * X b y,
      fun b => yukawa 1 (x' - y') * X b y'; μ] =
      yukawa 1 (x - y) * (yukawa 1 (x' - y') * cov[fun b => X b y, fun b => X b y'; μ]) := by
    rw [covariance_const_mul_left, covariance_const_mul_right]
  have key := cov_exchange Bg.MeanExchange.proof (μ := μ)
    (D₁ := fun b q => yukawa 1 (q.1 - q.2) * X b q.2)
    (D₂ := fun b q => yukawa 1 (q.1 - q.2) * X b q.2) hm hm
    (A := (∫⁻ x, g x) * ENNReal.ofReal K) (ENNReal.mul_ne_top hG ENNReal.ofReal_ne_top)
    (fun b x => (lintegral_mono fun y => bd b x y).trans (le_of_eq (by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_sub_left_eq_self g x])))
    (fun b x => (lintegral_mono fun y => bd b x y).trans (le_of_eq (by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_sub_left_eq_self g x])))
    (fun b y => (lintegral_mono fun x => bd b x y).trans (le_of_eq (by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self g y])))
    (fun b y => (lintegral_mono fun x => bd b x y).trans (le_of_eq (by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self g y])))
    (fun k x y x' y' => by
      simp only [add_sub_add_right_eq_sub, covariance_const_mul_left, covariance_const_mul_right,
        cov_shift hμ hX hX]) (by
      have inner (x : Plane) : ∫⁻ x', ∫⁻ y, ∫⁻ y', ‖cov[fun b => yukawa 1 (x - y) * X b y,
          fun b => yukawa 1 (x' - y') * X b y'; μ]‖ₑ ≤
          (∫⁻ x, g x) * ((∫⁻ x, g x) * ∫⁻ z, E z) := by
        calc _ ≤ ∫⁻ x', ∫⁻ y, ∫⁻ y', g (x - y) * (g (x' - y') * E (y - y')) := by
              refine lintegral_mono fun x' => lintegral_mono fun y => lintegral_mono fun y' => ?_
              dsimp only
              rw [cv, enorm_mul, enorm_mul, Real.enorm_of_nonneg (Kernels.yukawa_nonneg 1 _),
                Real.enorm_of_nonneg (Kernels.yukawa_nonneg 1 _), Real.enorm_eq_ofReal_abs]
              gcongr
              exact ENNReal.ofReal_le_ofReal (abs_cov_le hμ hc.le hX hX y y')
          _ = ∫⁻ y, ∫⁻ x', ∫⁻ y', g (x - y) * (g (x' - y') * E (y - y')) :=
              lintegral_lintegral_swap (Measurable.lintegral_prod_right'
                (f := fun p : (Plane × Plane) × Plane =>
                  g (x - p.1.2) * (g (p.1.1 - p.2) * E (p.1.2 - p.2)))
                (by fun_prop)).aemeasurable
          _ = ∫⁻ y, ∫⁻ y', ∫⁻ x', g (x - y) * (g (x' - y') * E (y - y')) :=
              lintegral_congr fun y => lintegral_lintegral_swap
                (by fun_prop : Measurable fun p : Plane × Plane =>
                  g (x - y) * (g (p.1 - p.2) * E (y - p.2))).aemeasurable
          _ = ∫⁻ y, g (x - y) * ((∫⁻ x, g x) * ∫⁻ z, E z) := by
              refine lintegral_congr fun y => ?_
              have e1 (y' : Plane) : ∫⁻ x', g (x - y) * (g (x' - y') * E (y - y')) =
                  g (x - y) * ((∫⁻ x, g x) * E (y - y')) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self g y']
              simp only [e1]
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ hG,
                lintegral_sub_left_eq_self E y]
          _ = _ := by
              rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top hG hE),
                lintegral_sub_left_eq_self g x]
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hG
        (ENNReal.mul_ne_top hG hE)) ?_) ((lintegral_mono inner).trans_eq (setLIntegral_const _ _))
      intro h2
      have h := BgMean.volume_real_unitCell
      simp [Measure.real, h2] at h)
  have e (b : Drift) (y : Plane) : ∫ x, yukawa 1 (x - y) * X b y = X b y := by
    rw [integral_mul_const, integral_sub_right_eq_self (yukawa 1) y, G1, one_mul]
  have k2 := key.2
  simp only [e] at k2
  exact k2.symm

end LocalField

end PlanarDrift.FlowOne
