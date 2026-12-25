module

public import PlanarDrift.Proofs.Model.KilledB.Basic
public import PlanarDrift.Proofs.Model.KilledB.Difference
public import PlanarDrift.Proofs.Model.KilledB.Limit
public import PlanarDrift.Proofs.Flow.Series.Data
public import PlanarDrift.Proofs.Flow.ComparisonB.Fn
public import PlanarDrift.Proofs.Bg.Kernels.YukawaBasic
public import PlanarDrift.Proofs.Bg.SpacesNew.Shift
public import PlanarDrift.Proofs.Model.Resolvent.Affine
public import PlanarDrift.Proofs.Model.Resolvent.Base
public import PlanarDrift.Proofs.Model.Resolvent.Kernel
public import PlanarDrift.Proofs.Model.Resolvent.Solves

/-! For `Flow.Difference.Stmt`, §7.7: the operator `𝖧 = (1-σΔ)⁻¹` in the plane on functions
with a finite integral of `e^{-c|x|} f²`. It is `resolventMean 0 b (√σ)`; its kernel decays
exponentially, and `𝖧f` is in `H¹` of every square and solves the equation there. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowClose

open KilledB

/-! ### The kernel -/

/-- The kernel of `𝖧` as a density. -/
private noncomputable def ker (r : ℝ) (x : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal ((r ^ 2)⁻¹ * yukawa (r ^ 2)⁻¹ x)

private theorem measurable_ker (r : ℝ) : Measurable (ker r) :=
  ((Res.measurable_yukawa _).const_mul _).ennreal_ofReal

private theorem measurable_ker_left (r : ℝ) (x : Plane) : Measurable fun y => ker r (x - y) :=
  (measurable_ker r).comp (measurable_const.sub measurable_id)

private theorem measurable_ker_right (r : ℝ) (y : Plane) : Measurable fun x => ker r (x - y) :=
  (measurable_ker r).comp (measurable_id.sub_const y)

private theorem ker_sub_comm (r : ℝ) (x y : Plane) : ker r (x - y) = ker r (y - x) := by
  rw [ker, ker, ← Kernels.yukawa_neg, neg_sub]

private theorem law_zero_eq' (b : Plane → Plane) (r : ℝ) (x : Plane) :
    resolventLaw 0 b r x = volume.withDensity fun y => ker r (x - y) := by
  have hm : Measurable fun y => ENNReal.ofReal (yukawa (r ^ 2)⁻¹ (x - y)) :=
    ((Res.measurable_yukawa _).comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have e : greenDensity 0 b (r ^ 2)⁻¹ x = fun y => ENNReal.ofReal (yukawa (r ^ 2)⁻¹ (x - y)) :=
    funext fun y => greenDensity_zero_left b _ x y
  rw [resolventLaw, green, e, ← withDensity_smul _ hm]
  congr 1
  funext y
  rw [Pi.smul_apply, smul_eq_mul, ker, ENNReal.ofReal_mul (by positivity)]

/-- Without a drift the law does not depend on the field. -/
theorem law_zero_congr (b b' : Plane → Plane) (r : ℝ) :
    resolventLaw 0 b r = resolventLaw 0 b' r := by
  funext x; rw [law_zero_eq', law_zero_eq']

private theorem lintegral_law (b : Plane → Plane) (r : ℝ) (x : Plane) {F : Plane → ℝ≥0∞}
    (hF : AEMeasurable F volume) :
    ∫⁻ y, F y ∂resolventLaw 0 b r x = ∫⁻ y, ker r (x - y) * F y := by
  rw [law_zero_eq', lintegral_withDensity_eq_lintegral_mul₀
    (measurable_ker_left r x).aemeasurable hF]
  rfl

/-- `𝖧f` is the convolution with the kernel. -/
theorem freeMean_eq (b : Plane → Plane) (r : ℝ) (f : Plane → ℝ) (x : Plane) :
    resolventMean 0 b r f x = ∫ y, (r ^ 2)⁻¹ * yukawa (r ^ 2)⁻¹ (x - y) * f y := by
  rw [resolventMean, law_zero_eq', integral_withDensity_eq_integral_toReal_smul
    (measurable_ker_left r x)
    (.of_forall fun y => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [ker, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Kernels.yukawa_nonneg _ _))]

theorem exp_weight_ge {c l : ℝ} (hc : 0 ≤ c) {x : Plane} (hx : x ∈ openSquare 0 l) :
    1 ≤ ENNReal.ofReal (Real.exp (c * l)) * ENNReal.ofReal (Real.exp (-(c * ‖x‖))) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.one_le_ofReal]
  refine Real.one_le_exp ?_
  have := mul_le_mul_of_nonneg_left (FlowSeries.norm_le_of_mem hx) hc
  linarith

private theorem sq_lintegral_le (b : Plane → Plane) {r : ℝ} (hr : 0 < r) (x : Plane)
    {f : Plane → ℝ} (hf : AEStronglyMeasurable f volume) :
    (∫⁻ y, ‖f y‖ₑ ∂resolventLaw 0 b r x) ^ 2 ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 ∂resolventLaw 0 b r x := by
  rw [law_zero_congr b 0]
  have := isProbabilityMeasure_resolventLaw (η := 0) (b := 0) Resolvent.Law.proof hr
    measurable_zero (by simp) x
  have hf' : AEStronglyMeasurable f (resolventLaw 0 0 r x) :=
    hf.mono_ac (Res.resolventLaw_ac 0 r _ x)
  rw [← eLpNorm_one_eq_lintegral_enorm hf', ← Spaces.eLpNorm_two_sq hf']
  exact pow_le_pow_left' (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)) 2

/-- The bound of `𝖧` in `L²` with a weight: the integral of `(𝖧|f|)²` over a square with side `l`
is at most `C e^{cl}` times that of `e^{-c|x|} f²` over the plane. -/
theorem exists_weighted : ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (σ c l : ℝ) (b : Plane → Plane)
    (f : Plane → ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ c → c ≤ c₀ → AEStronglyMeasurable f volume →
    ∫⁻ x in openSquare 0 l, (∫⁻ y, ‖f y‖ₑ ∂resolventLaw 0 b (√σ) x) ^ 2 ≤
      ENNReal.ofReal (C * Real.exp (c * l)) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (-(c * ‖y‖))) * ‖f y‖ₑ ^ 2 := by
  obtain ⟨C, c₁, hc₁, H⟩ := Resolvent.Law.proof 0
  refine ⟨max C 1, c₁ / 2, by positivity, by positivity, fun σ c l b f hσ hc hcc hf => ?_⟩
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hr : 0 < √σ := Real.sqrt_pos.2 hσ0
  have hr2 : √σ ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [hσ.2]⟩
  set r := √σ with hrd
  set W : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(c * ‖x‖))) with hW
  have hWm : Measurable W := by fun_prop
  have hF : AEMeasurable (fun y => ‖f y‖ₑ ^ 2) volume := hf.enorm.pow_const 2
  have hM : ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖z‖)) * ker r z ≤ ENNReal.ofReal (max C 1) := by
    have h1 := ((H 0 r 0 le_rfl hr (by simp) measurable_zero (by simp)).2 0).2
    rw [lintegral_law _ _ _ (by fun_prop)] at h1
    refine le_trans (lintegral_mono fun z => ?_) (h1.trans (ENNReal.ofReal_le_ofReal
      (le_max_left _ _)))
    rw [ker_sub_comm, sub_zero, mul_comm]
    gcongr
    rw [le_div_iff₀ hr]
    have := norm_nonneg z
    have h3 : c * r ≤ c₁ := by nlinarith
    nlinarith
  have hinner : ∀ y, ∫⁻ x, W x * ker r (x - y) ≤ ENNReal.ofReal (max C 1) * W y := fun y => by
    calc ∫⁻ x, W x * ker r (x - y)
        ≤ ∫⁻ x, W y * (ENNReal.ofReal (Real.exp (c * ‖x - y‖)) * ker r (x - y)) := by
          refine lintegral_mono fun x => ?_
          rw [← mul_assoc]
          gcongr
          rw [hW]
          simp only
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have h1 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
            have := norm_sub_le x (x - y); rwa [sub_sub_cancel] at this
          nlinarith
      _ = W y * ∫⁻ x, (ENNReal.ofReal (Real.exp (c * ‖x - y‖)) * ker r (x - y)) :=
          lintegral_const_mul _ (((by fun_prop : Measurable fun x : Plane =>
            ENNReal.ofReal (Real.exp (c * ‖x - y‖)))).mul
            (measurable_ker_right r y))
      _ = W y * ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖z‖)) * ker r z := by
          rw [lintegral_sub_right_eq_self fun z => ENNReal.ofReal (Real.exp (c * ‖z‖)) * ker r z]
      _ ≤ _ := by rw [mul_comm]; gcongr
  have hker2 : Measurable fun p : Plane × Plane => ker r (p.1 - p.2) :=
    (measurable_ker r).comp (measurable_fst.sub measurable_snd)
  calc ∫⁻ x in openSquare 0 l, (∫⁻ y, ‖f y‖ₑ ∂resolventLaw 0 b r x) ^ 2
      ≤ ∫⁻ x in openSquare 0 l, ENNReal.ofReal (Real.exp (c * l)) *
          (W x * ∫⁻ y, ker r (x - y) * ‖f y‖ₑ ^ 2) := by
        refine setLIntegral_mono' (NormsGrid.measurableSet_openSquare 0 l) fun x hx => ?_
        refine (sq_lintegral_le b hr x hf).trans ?_
        rw [lintegral_law _ _ _ hF, ← mul_assoc]
        exact le_mul_of_one_le_left' (exp_weight_ge hc hx)
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (c * l)) *
          (W x * ∫⁻ y, ker r (x - y) * ‖f y‖ₑ ^ 2) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Real.exp (c * l)) *
          ∫⁻ x, ∫⁻ y, W x * ker r (x - y) * ‖f y‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_congr fun x => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp only [mul_assoc, hW]
    _ = ENNReal.ofReal (Real.exp (c * l)) *
          ∫⁻ y, ∫⁻ x, W x * ker r (x - y) * ‖f y‖ₑ ^ 2 := by
        rw [lintegral_lintegral_swap]
        exact ((hWm.comp measurable_fst).mul hker2).aemeasurable.mul
          (hF.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    _ ≤ ENNReal.ofReal (Real.exp (c * l)) *
          ∫⁻ y, ENNReal.ofReal (max C 1) * (W y * ‖f y‖ₑ ^ 2) := by
        gcongr with y
        rw [lintegral_mul_const _ (f := fun x => W x * ker r (x - y))
          (hWm.mul (measurable_ker_right r y)), ← mul_assoc]
        gcongr
        exact hinner y
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp _)]

/-- The norm in a square from the integral with the weight. -/
theorem lintegral_square_le {c l : ℝ} (hc : 0 ≤ c) (f : Plane → ℝ) :
    ∫⁻ x in openSquare 0 l, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp (c * l)) *
      ∫⁻ y, ENNReal.ofReal (Real.exp (-(c * ‖y‖))) * ‖f y‖ₑ ^ 2 := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' (NormsGrid.measurableSet_openSquare 0 l) fun x hx => ?_).trans
    (setLIntegral_le_lintegral (openSquare 0 l) _)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left' (exp_weight_ge hc hx)

theorem memLp_two_of_lintegral {μ : Measure Plane} {f : Plane → ℝ}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≠ ∞) : MemLp f 2 μ := by
  rw [← Spaces.eLpNorm_two_sq hf] at h
  exact lt_top_iff_ne_top.2 fun h' => h (by rw [h']; rfl)

end PlanarDrift.FlowClose
