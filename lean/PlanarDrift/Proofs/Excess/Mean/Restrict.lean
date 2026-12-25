module

public import PlanarDrift.Proofs.Excess.Mean.Integrable
public import PlanarDrift.Proofs.Bg.Mean.Square
public import PlanarDrift.Proofs.Excess.Mean.Energy

/-! `Excess.Restrict`, (12.26), §12.4: averages over a square of side `r`,
restricted to the event `𝒢`, against the stationary means. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ExcMean

/-! ### A bound of the integral over a small set -/

/-- `∫_S (√m w + m) ≤ ν(S)^{1/4} M (8 + W/2)` if `∫m² ≤ 25 M` and `∫w² ≤ W`. -/
lemma setIntegral_small {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {m w : α → ℝ} (hm : Measurable m) (hw : Measurable w) {Cm Cw : ℝ} (hmb : ∀ a, |m a| ≤ Cm)
    (hwb : ∀ a, |w a| ≤ Cw) (hm0 : ∀ a, 0 ≤ m a) {M W : ℝ} (hM : 1 ≤ M)
    (hm2 : ∫ a, m a ^ 2 ∂ν ≤ 25 * M) (hw2 : ∫ a, w a ^ 2 ∂ν ≤ W) (S : Set α) :
    ∫ a in S, (Real.sqrt (m a) * w a + m a) ∂ν ≤ ν.real S ^ (1 / 4 : ℝ) * (M * (8 + W / 2)) := by
  have hW : 0 ≤ W := (integral_nonneg fun a => sq_nonneg _).trans hw2
  set t := ν.real S ^ (1 / 4 : ℝ) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg measureReal_nonneg _
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := ν) (s := S)) with h0 | h0
  · have : ν S = 0 := (measureReal_eq_zero_iff).1 h0.symm
    rw [setIntegral_measure_zero _ this]
    positivity
  have htpos : 0 < t := Real.rpow_pos_of_pos h0 _
  have ht4 : t ^ 4 = ν.real S := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg]
    norm_num
  have ht1 : t ≤ 1 := Real.rpow_le_one measureReal_nonneg measureReal_le_one (by norm_num)
  set K := 5 * M with hK
  have hK0 : 0 < K := by positivity
  have hmi : Integrable m ν := Integrable.of_bound hm.aestronglyMeasurable Cm
    (ae_of_all _ hmb)
  have hm2i : Integrable (fun a => m a ^ 2) ν :=
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (Cm ^ 2) (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmb a) 2)
  have hw2i : Integrable (fun a => w a ^ 2) ν :=
    Integrable.of_bound (hw.pow_const 2).aestronglyMeasurable (Cw ^ 2) (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hwb a) 2)
  have hsw : Integrable (fun a => Real.sqrt (m a) * w a) ν := by
    refine Integrable.of_bound ((hm.sqrt.mul hw).aestronglyMeasurable)
      (Real.sqrt Cm * Cw) (ae_of_all _ fun a => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul (Real.sqrt_le_sqrt ((le_abs_self _).trans (hmb a))) (hwb a)
      (abs_nonneg _) (Real.sqrt_nonneg _)
  -- the integral of `m` over `S`
  have hm1 : ∫ a in S, m a ∂ν ≤ K * t ^ 2 := by
    have hpt : ∀ a, m a ≤ (m a ^ 2 * (t ^ 2 / K) + K / t ^ 2) / 2 := by
      intro a
      have h := two_mul_le_add_sq (m a * (t / Real.sqrt K)) (Real.sqrt K / t)
      have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK0).ne'
      have e1 : 2 * (m a * (t / Real.sqrt K)) * (Real.sqrt K / t) = 2 * m a := by
        field_simp
      have e2 : (m a * (t / Real.sqrt K)) ^ 2 = m a ^ 2 * (t ^ 2 / K) := by
        rw [mul_pow, div_pow, Real.sq_sqrt hK0.le]
      have e3 : (Real.sqrt K / t) ^ 2 = K / t ^ 2 := by
        rw [div_pow, Real.sq_sqrt hK0.le]
      rw [e1, e2, e3] at h
      linarith only [h]
    have hi : Integrable (fun a => (m a ^ 2 * (t ^ 2 / K) + K / t ^ 2) / 2) ν :=
      ((hm2i.mul_const _).add (integrable_const _)).div_const _
    refine (setIntegral_mono hmi.integrableOn hi.integrableOn hpt).trans ?_
    rw [integral_div, integral_add (hm2i.mul_const _).integrableOn (integrable_const _),
      integral_mul_const, setIntegral_const, smul_eq_mul, ← ht4]
    have h1 : ∫ a in S, m a ^ 2 ∂ν ≤ K ^ 2 := by
      refine (setIntegral_le_integral hm2i (ae_of_all _ fun a => sq_nonneg _)).trans
        (hm2.trans ?_)
      rw [hK]
      linarith only [le_mul_of_one_le_left (zero_le_one.trans hM) hM, hM]
    have h2 : (∫ a in S, m a ^ 2 ∂ν) * (t ^ 2 / K) ≤ K * t ^ 2 := by
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h3 : t ^ 4 * (K / t ^ 2) = K * t ^ 2 := by
      field_simp
    linarith only [h2, h3]
  -- the product
  have hpt : ∀ a, Real.sqrt (m a) * w a ≤ (m a / t + t * w a ^ 2) / 2 := by
    intro a
    have h := two_mul_le_add_sq (Real.sqrt (m a) / Real.sqrt t) (Real.sqrt t * w a)
    have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 htpos).ne'
    have e1 : 2 * (Real.sqrt (m a) / Real.sqrt t) * (Real.sqrt t * w a) =
        2 * (Real.sqrt (m a) * w a) := by
      field_simp
    rw [e1, div_pow, mul_pow, Real.sq_sqrt (hm0 a), Real.sq_sqrt htpos.le] at h
    linarith only [h]
  have hsw' : ∫ a in S, Real.sqrt (m a) * w a ∂ν ≤ (K * t + t * W) / 2 := by
    have hi : Integrable (fun a => (m a / t + t * w a ^ 2) / 2) ν :=
      ((hmi.div_const _).add (hw2i.const_mul _)).div_const _
    refine (setIntegral_mono hsw.integrableOn hi.integrableOn hpt).trans ?_
    rw [integral_div, integral_add (hmi.div_const _).integrableOn
      (hw2i.const_mul _).integrableOn, integral_div, integral_const_mul]
    have h1 : (∫ a in S, m a ∂ν) / t ≤ K * t := by
      rw [div_le_iff₀ htpos]
      calc _ ≤ K * t ^ 2 := hm1
        _ = K * t * t := by ring
    have h2 : ∫ a in S, w a ^ 2 ∂ν ≤ W :=
      (setIntegral_le_integral hw2i (ae_of_all _ fun a => sq_nonneg _)).trans hw2
    have h3 := mul_le_mul_of_nonneg_left h2 htpos.le
    linarith only [h1, h3]
  rw [integral_add hsw.integrableOn hmi.integrableOn]
  have h1 : K * t ^ 2 ≤ K * t := by
    refine mul_le_mul_of_nonneg_left ?_ hK0.le
    rw [sq]
    exact mul_le_of_le_one_left ht0 ht1
  have h2 : t * W ≤ t * (M * W) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hW hM) ht0
  have h3 : 0 ≤ t * M := mul_nonneg ht0 (zero_le_one.trans hM)
  rw [hK] at hm1 hsw' h1
  linarith only [hm1, hsw', h1, h2, h3]

/-! ### The squares of side `r` -/

/-- Lebesgue measure on the square, normalized. -/
noncomputable def sqMeasure (x : Plane) (r : ℝ) : Measure Plane :=
  (volume (openSquare x r))⁻¹ • volume.restrict (openSquare x r)

lemma sqMeasure_prob (x : Plane) {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (sqMeasure x r) := by
  have := Spaces.isFiniteMeasure_openSquare x r
  have h0 : volume (openSquare x r) ≠ 0 := by
    intro h
    have := volume_real_openSquare_pos x hr
    simp [measureReal_def, h] at this
  have h1 : volume (openSquare x r) ≠ ∞ := by
    have h := measure_ne_top (volume.restrict (openSquare x r)) univ
    rwa [Measure.restrict_apply_univ] at h
  constructor
  rw [sqMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 h1]

lemma integral_sqMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Plane) (r : ℝ)
    (f : Plane → E) : ∫ y, f y ∂(sqMeasure x r) = ⨍ y in openSquare x r, f y := by
  rw [sqMeasure, setAverage_eq, integral_smul_measure, ENNReal.toReal_inv, measureReal_def]

section Square

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ} {x : Plane} {r : ℝ}

/-- The mean over the drift of a nice field is periodic and bounded. -/
lemma mean_periodic_nice (hQ : IsDriftLaw μ Q) {F : Drift → Plane → ℝ} (hF : Nice F) :
    LocallyIntegrable (fun y => ∫ b, F b y ∂μ) volume ∧
      ∀ k : Fin 2 → ℤ, ∀ᵐ y, ∫ b, F b (y + latticePoint k) ∂μ = ∫ b, F b y ∂μ := by
  obtain ⟨C, hC⟩ := hF.bdd
  have hm : StronglyMeasurable fun y => ∫ b, F b y ∂μ :=
    StronglyMeasurable.integral_prod_left' (f := Function.uncurry F) hF.meas.stronglyMeasurable
  refine ⟨?_, fun k => ae_of_all _ fun y => ?_⟩
  · refine (memLp_top_of_bound hm.aestronglyMeasurable C (ae_of_all _ fun y => ?_)
      ).locallyIntegrable le_top
    have := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ fun b => hC b y)
    simpa using this
  · have hsm : Measurable (Drift.shift (latticePoint k)) := (Drift.continuous_shift _).measurable
    have hfm : Measurable fun b => F b y := hF.meas.comp (measurable_prodMk_right (y := y))
    have h1 := integral_map (μ := μ) hsm.aemeasurable (f := fun b => F b y)
      hfm.aestronglyMeasurable
    rw [hQ.stationary k] at h1
    rw [h1]
    exact integral_congr_ae (ae_of_all _ fun b => (hF.stat k b y).symm)

/-- `𝔼⨍_I F` against `⟨F⟩`, from `Bg.SquareMean`. -/
lemma square_mean {C : ℝ} (hC : ∀ (r : ℝ) (z : Plane) (m : Plane → ℝ), 1 ≤ r →
      LocallyIntegrable m volume → (∀ k : Fin 2 → ℤ, ∀ᵐ y, m (y + latticePoint k) = m y) →
      |(⨍ y in openSquare z r, m y) - ∫ y in unitCell, m y| ≤ C / r * ∫ y in unitCell, |m y|)
    (hQ : IsDriftLaw μ Q) (hr : 1 ≤ r) {F B : Drift → Plane → ℝ} (hF : Nice F) (hB : Nice B)
    (hFB : ∀ b y, |F b y| ≤ B b y) :
    |(∫ a, F a.1 a.2 ∂(μ.prod (sqMeasure x r))) - stationaryMean μ F| ≤
      |C| / r * stationaryMean μ B := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have := sqMeasure_prob x hr0
  obtain ⟨hloc, hper⟩ := mean_periodic_nice hQ hF
  have hFi : Integrable (Function.uncurry F) (μ.prod (sqMeasure x r)) := hF.integrable _
  have hFc : Integrable (Function.uncurry F) (μ.prod cellMeasure) := hF.integrable _
  have hBc : Integrable (Function.uncurry B) (μ.prod cellMeasure) := hB.integrable _
  have e1 : ∫ a, F a.1 a.2 ∂(μ.prod (sqMeasure x r)) =
      ⨍ y in openSquare x r, ∫ b, F b y ∂μ := by
    rw [← integral_sqMeasure]
    exact integral_prod_symm _ hFi
  have e2 : stationaryMean μ F = ∫ y in unitCell, ∫ b, F b y ∂μ := by
    rw [stationaryMean, ← cellMeasure_def, integral_integral_swap hFc]
  have e3 : ∫ y in unitCell, |∫ b, F b y ∂μ| ≤ stationaryMean μ B := by
    rw [stationaryMean, ← cellMeasure_def, integral_integral_swap hBc]
    have hBr : Integrable (fun y => ∫ b, B b y ∂μ) cellMeasure := hBc.integral_prod_right
    have hFr : Integrable (fun y => ∫ b, F b y ∂μ) cellMeasure := hFc.integral_prod_right
    refine integral_mono hFr.abs hBr fun y => ?_
    obtain ⟨CB, hCB⟩ := hB.bdd
    have hBy : Integrable (fun b => B b y) μ :=
      Integrable.of_bound (hB.meas.comp (measurable_prodMk_right (y := y))).aestronglyMeasurable
        CB (ae_of_all _ fun b => hCB b y)
    have h := norm_integral_le_of_norm_le (μ := μ) (f := fun b => F b y) hBy
      (ae_of_all _ fun b => hFB b y)
    exact h
  have h := hC r x _ hr hloc hper
  rw [e1, e2]
  refine h.trans ?_
  have h0 : 0 ≤ ∫ y in unitCell, |∫ b, F b y ∂μ| := integral_nonneg fun y => abs_nonneg _
  exact mul_le_mul (div_le_div_of_nonneg_right (le_abs_self C) hr0.le) e3 h0 (by positivity)

end Square

/-! ### The bounds of the five fields -/

lemma Nice.comp_continuous {f : Drift → Plane → ℝ} (hf : Nice f) {g : ℝ → ℝ}
    (hg : Continuous g) : Nice fun b x => g (f b x) := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨hg.measurable.comp hf.meas, ⟨D, fun b x => hD _ ?_⟩, fun k b x => ?_⟩
  · have h := hC b x
    rw [Real.norm_eq_abs, abs_le] at h
    exact h
  · simp only [hf.stat]

/-- `1 + ρ + ρ⁻¹ + k²/ρ + |r𝐞|²`. -/
noncomputable def moment (η r : ℝ) (b : Drift) (x : Plane) : ℝ :=
  1 + density η b r x + (density η b r x)⁻¹ + stream η b r x ^ 2 * (density η b r x)⁻¹ +
    ‖r • residual η b r x‖ ^ 2

/-- `√(ρ|∇Φ|²) + |ξ/r|`. -/
noncomputable def energyRoot (η r : ℝ) (p : Plane) (b : Drift) (x : Plane) : ℝ :=
  Real.sqrt (density η b r x * ‖positionGrad η b r p x‖ ^ 2) + |meanShift η b r p x / r|

/-- The common bound of the five fields. -/
noncomputable def fieldBound (η r : ℝ) (p : Plane) (b : Drift) (x : Plane) : ℝ :=
  Real.sqrt (moment η r b x) * energyRoot η r p b x + moment η r b x

section Bounds

variable {η r : ℝ} {p : Plane}

lemma nice_moment (h : Fields η r p) (hinv : Nice fun (b : Drift) x => (density η b r x)⁻¹) :
    Nice (moment η r) := by
  have hk : Nice fun (b : Drift) x => stream η b r x ^ 2 := by
    have e : (fun (b : Drift) x => stream η b r x ^ 2) =
        fun (b : Drift) x => stream η b r x * stream η b r x := by
      funext b x; rw [sq]
    rw [e]
    exact h.stream.mul h.stream
  have he : Nice fun (b : Drift) x => ‖r • residual η b r x‖ ^ 2 := by
    have e : (fun (b : Drift) x => ‖r • residual η b r x‖ ^ 2) =
        fun (b : Drift) x => ⟪r • residual η b r x, r • residual η b r x⟫ := by
      funext b x; rw [real_inner_self_eq_norm_sq]
    rw [e]
    exact ((Nice.const r).smul h.res).inner ((Nice.const r).smul h.res)
  exact ((((Nice.const 1).add h.rho).add hinv).add (hk.mul hinv)).add he

lemma nice_energyRoot (h : Fields η r p) : Nice (energyRoot η r p) := by
  have h1 := h.energy.comp_continuous Real.continuous_sqrt
  have h2 : Nice fun (b : Drift) x => |meanShift η b r p x / r| := by
    have e : (fun (b : Drift) x => |meanShift η b r p x / r|) =
        fun (b : Drift) x => |meanShift η b r p x * r⁻¹| := by
      funext b x; rw [div_eq_mul_inv]
    rw [e]
    exact (h.shift.mul (Nice.const _)).comp_continuous continuous_abs
  exact h1.add h2

lemma nice_fieldBound (h : Fields η r p) (hinv : Nice fun (b : Drift) x => (density η b r x)⁻¹) :
    Nice (fieldBound η r p) :=
  (((nice_moment h hinv).comp_continuous Real.continuous_sqrt).mul (nice_energyRoot h)).add
    (nice_moment h hinv)

/-- The algebra of the pointwise bounds. -/
lemma field_bounds {ρ k ξ r : ℝ} {P e : Plane} (hρ : 0 < ρ) (hr : 0 < r) :
    let m := 1 + ρ + ρ⁻¹ + k ^ 2 * ρ⁻¹ + ‖r • e‖ ^ 2
    let w := Real.sqrt (ρ * ‖P‖ ^ 2) + |ξ / r|
    let B := Real.sqrt m * w + m
    ‖ρ • P - k • rot P‖ ≤ B ∧ ‖P‖ ≤ B ∧ ‖ξ • e‖ ≤ B ∧ |ρ - 1| ≤ B ∧ |k| ≤ B := by
  intro m w B
  have hρi : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hk2 : 0 ≤ k ^ 2 * ρ⁻¹ := by positivity
  have he2 : 0 ≤ ‖r • e‖ ^ 2 := sq_nonneg _
  have hm : 0 ≤ m := by positivity
  have hw : 0 ≤ w := by positivity
  have hmw : 0 ≤ Real.sqrt m * w := by positivity
  have hmB : m ≤ B := le_add_of_nonneg_left hmw
  have hsw : Real.sqrt m * w ≤ B := le_add_of_nonneg_right hm
  have hs : Real.sqrt (ρ * ‖P‖ ^ 2) = Real.sqrt ρ * ‖P‖ := by
    rw [Real.sqrt_mul hρ.le, Real.sqrt_sq (norm_nonneg _)]
  have hw1 : Real.sqrt ρ * ‖P‖ ≤ w := by
    rw [← hs]; exact le_add_of_nonneg_right (abs_nonneg _)
  have hw2 : |ξ / r| ≤ w := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have key : ∀ a : ℝ, 0 ≤ a → a ^ 2 ≤ m * ρ → a * ‖P‖ ≤ Real.sqrt m * w := by
    intro a ha h
    have h1 : a ≤ Real.sqrt m * Real.sqrt ρ := by
      rw [← Real.sqrt_mul hm]
      exact Real.le_sqrt_of_sq_le h
    calc a * ‖P‖ ≤ Real.sqrt m * Real.sqrt ρ * ‖P‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = Real.sqrt m * (Real.sqrt ρ * ‖P‖) := by ring
      _ ≤ Real.sqrt m * w := mul_le_mul_of_nonneg_left hw1 (Real.sqrt_nonneg _)
  have hmρ : ρ * ρ + k ^ 2 ≤ m * ρ := by
    have h1 : ρ + k ^ 2 * ρ⁻¹ ≤ m := by
      simp only [m]; linarith only [hρi, he2]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1 hρ.le)
    field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hn : ‖ρ • P - k • rot P‖ ^ 2 = (ρ * ρ + k ^ 2) * ‖P‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rot,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have h1 : ‖ρ • P - k • rot P‖ = Real.sqrt (ρ * ρ + k ^ 2) * ‖P‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (ρ • P - k • rot P)), hn,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    rw [h1]
    refine (key _ (Real.sqrt_nonneg _) ?_).trans hsw
    rw [Real.sq_sqrt (by positivity)]
    exact hmρ
  · have h1 : (1 : ℝ) ^ 2 ≤ m * ρ := by
      have h2 : ρ⁻¹ ≤ m := by simp only [m]; linarith only [hρ, hk2, he2]
      have h3 := mul_le_mul_of_nonneg_right h2 hρ.le
      rw [inv_mul_cancel₀ hρ.ne'] at h3
      simpa using h3
    have h := key 1 zero_le_one h1
    rw [one_mul] at h
    exact h.trans hsw
  · have h1 : ‖ξ • e‖ = |ξ / r| * ‖r • e‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hr]
      field_simp
    have h2 : ‖r • e‖ ≤ Real.sqrt m := by
      refine Real.le_sqrt_of_sq_le ?_
      simp only [m]; linarith only [hρ, hρi, hk2]
    rw [h1, mul_comm]
    exact (mul_le_mul h2 hw2 (abs_nonneg _) (Real.sqrt_nonneg _)).trans hsw
  · refine le_trans ?_ hmB
    rw [abs_le]
    constructor <;> simp only [m] <;> linarith only [hρ, hρi, hk2, he2]
  · refine le_trans ?_ hmB
    have h1 : |k| ≤ (ρ + k ^ 2 * ρ⁻¹) / 2 := by
      have h := two_mul_le_add_sq (Real.sqrt ρ) (|k| / Real.sqrt ρ)
      have h0 : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
      have e1 : 2 * Real.sqrt ρ * (|k| / Real.sqrt ρ) = 2 * |k| := by
        field_simp
      rw [e1, div_pow, sq_abs, Real.sq_sqrt hρ.le, div_eq_mul_inv] at h
      linarith only [h]
    simp only [m]; linarith only [h1, hρ, hρi, hk2, he2]

/-- `m² ≤ 25 (1 + ρ⁸ + ρ⁻⁸ + |k|⁸ + |r𝐞|⁸)`. -/
lemma moment_sq_le (a c k n : ℝ) :
    (1 + a + c + k ^ 2 * c + n ^ 2) ^ 2 ≤
      25 * (1 + a ^ 8 + c ^ 8 + |k| ^ 8 + n ^ 8) := by
  have h8 : |k| ^ 8 = k ^ 8 := by
    rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, pow_mul, sq_abs]
  rw [h8]
  have p4 : ∀ x : ℝ, x ^ 4 ≤ 1 + x ^ 8 := fun x => by
    linarith only [sq_nonneg (x ^ 4 - 1), sq_nonneg (x ^ 4)]
  have p2 : ∀ x : ℝ, x ^ 2 ≤ 1 + x ^ 8 := fun x => by
    linarith only [sq_nonneg (x ^ 2 - 1), sq_nonneg (x ^ 4), p4 x]
  have h1 : (1 + a + c + k ^ 2 * c + n ^ 2) ^ 2 ≤
      5 * (1 + a ^ 2 + c ^ 2 + (k ^ 2 * c) ^ 2 + (n ^ 2) ^ 2) := by
    linarith only [sq_nonneg (1 - a), sq_nonneg (1 - c), sq_nonneg (1 - k ^ 2 * c),
      sq_nonneg (1 - n ^ 2), sq_nonneg (a - c), sq_nonneg (a - k ^ 2 * c),
      sq_nonneg (a - n ^ 2), sq_nonneg (c - k ^ 2 * c), sq_nonneg (c - n ^ 2),
      sq_nonneg (k ^ 2 * c - n ^ 2)]
  have h2 : (k ^ 2 * c) ^ 2 ≤ (k ^ 8 + c ^ 4) / 2 := by
    linarith only [sq_nonneg (k ^ 4 - c ^ 2)]
  have h3 : (n ^ 2) ^ 2 ≤ 1 + n ^ 8 := by
    rw [← pow_mul]; exact p4 n
  have h4 : 0 ≤ a ^ 8 := by positivity
  have h5 : 0 ≤ c ^ 8 := by positivity
  have h6 : 0 ≤ k ^ 8 := by positivity
  have h7 : 0 ≤ n ^ 8 := by positivity
  linarith only [h1, h2, h3, h4, h5, h6, h7, p2 a, p2 c, p4 c]

end Bounds

end ExcMean

open ExcMean

theorem Excess.Restrict.proof : Excess.Restrict.Stmt := by
  have hreg : Excess.MeanShiftRegular.Stmt :=
    Excess.MeanShiftRegular.proof
  have hC : Model.Continuous.Stmt :=
    continuous_fields_drift
  have hEn : Excess.MeanEnergy.Stmt :=
    Excess.MeanEnergy.proof
  obtain ⟨C₀, hSq⟩ := Bg.SquareMean.proof
  set D := |C₀| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  set A := 14 + 6 * D with hA
  have hA0 : 0 < A := by linarith only [hA, hD0]
  refine ⟨(D + 1) * A + 4 * D + 1, by positivity, ?_⟩
  intro μ _ Q hQ η r hη hr hσ x p G M hp hG hM γ
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hM1 := one_le_of_moments hM
  have := sqMeasure_prob x hr0
  have h := fields hreg hC hη hr0 p
  obtain ⟨Kg, hKg1, hKg⟩ := gauge_bounds Gauge.Density.proof Gauge.Residual.proof hη.le hr0
  have hρ0 : ∀ (b : Drift) y, 0 < density η b r y := fun b y =>
    lt_of_lt_of_le (inv_pos.2 (zero_lt_one.trans_le hKg1)) (hKg b y).1
  have hinv : Nice fun (b : Drift) x => (density η b r x)⁻¹ := by
    refine ⟨h.rho.meas.inv, ⟨Kg, fun b y => ?_⟩, fun k b y => by simp only [h.rho.stat]⟩
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hρ0 b y).le)]
    exact inv_le_of_inv_le₀ (zero_lt_one.trans_le hKg1) (hKg b y).1
  have nm := nice_moment h hinv
  have nw := nice_energyRoot h
  have nB := nice_fieldBound h hinv
  have nE := h.energy
  have nq := h.quot
  have hm0 : ∀ b y, 0 ≤ moment η r b y := fun b y => by
    have hρ := (hρ0 b y).le
    have hρi := inv_nonneg.2 hρ
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg zero_le_one hρ) hρi)
      (mul_nonneg (sq_nonneg _) hρi)) (sq_nonneg _)
  have hn0 : ∀ F : Drift → Plane → ℝ, (∀ b y, 0 ≤ F b y) → 0 ≤ stationaryMean μ F :=
    fun F hF => integral_nonneg fun b => integral_nonneg fun y => hF b y
  -- the energy and `ξ`
  have hE0 : 0 ≤ stationaryMean μ (fun b y => density η b r y * ‖positionGrad η b r p y‖ ^ 2) :=
    hn0 _ fun b y => mul_nonneg (hρ0 b y).le (sq_nonneg _)
  have ha0 : 0 ≤ stationaryMean μ (fun b y => (meanShift η b r p y / r) ^ 2) :=
    hn0 _ fun b y => sq_nonneg _
  have hb0 : 0 ≤ stationaryMean μ
      (fun b y => density η b r y * (meanShift η b r p y / r) ^ 2) :=
    hn0 _ fun b y => mul_nonneg (hρ0 b y).le (sq_nonneg _)
  have hen := hEn μ Q hQ η r hη hr0 p hp
  have hE2 : stationaryMean μ (fun b y => density η b r y * ‖positionGrad η b r p y‖ ^ 2) ≤ 2 := by
    rw [hen]; linarith only [hσ.2, ha0, hb0]
  have ha4 : stationaryMean μ (fun b y => (meanShift η b r p y / r) ^ 2) ≤ 4 := by
    linarith only [hσ.2, hen, hE0, hb0]
  -- the square of `w`
  have nw2 : Nice fun b y => energyRoot η r p b y ^ 2 := by
    have e : (fun b y => energyRoot η r p b y ^ 2) =
        fun b y => energyRoot η r p b y * energyRoot η r p b y := by
      funext b y; rw [sq]
    rw [e]
    exact nw.mul nw
  have hw2 : stationaryMean μ (fun b y => energyRoot η r p b y ^ 2) ≤ 12 := by
    have nS := (nE.add nq).mul (Nice.const (2 : ℝ))
    have hmono : stationaryMean μ (fun b y => energyRoot η r p b y ^ 2) ≤
        stationaryMean μ (fun b y => (density η b r y * ‖positionGrad η b r p y‖ ^ 2 +
          (meanShift η b r p y / r) ^ 2) * 2) := by
      have i1 : Integrable (fun a : Drift × Plane => energyRoot η r p a.1 a.2 ^ 2)
          (μ.prod cellMeasure) := nw2.integrable cellMeasure
      have i2 : Integrable (fun a : Drift × Plane =>
          (density η a.1 r a.2 * ‖positionGrad η a.1 r p a.2‖ ^ 2 +
            (meanShift η a.1 r p a.2 / r) ^ 2) * 2) (μ.prod cellMeasure) :=
        nS.integrable cellMeasure
      rw [nw2.mean_eq, nS.mean_eq]
      refine integral_mono i1 i2 fun a => ?_
      have h0 : 0 ≤ density η a.1 r a.2 * ‖positionGrad η a.1 r p a.2‖ ^ 2 :=
        mul_nonneg (hρ0 _ _).le (sq_nonneg _)
      have h1 := add_sq_le (a := Real.sqrt (density η a.1 r a.2 *
        ‖positionGrad η a.1 r p a.2‖ ^ 2)) (b := |meanShift η a.1 r p a.2 / r|)
      rw [Real.sq_sqrt h0, sq_abs] at h1
      unfold energyRoot
      linarith only [h1]
    have e : stationaryMean μ (fun b y => (density η b r y * ‖positionGrad η b r p y‖ ^ 2 +
          (meanShift η b r p y / r) ^ 2) * 2) =
        (stationaryMean μ (fun b y => density η b r y * ‖positionGrad η b r p y‖ ^ 2) +
          stationaryMean μ (fun b y => (meanShift η b r p y / r) ^ 2)) * 2 := by
      rw [← nE.mean_add nq]
      simp only [stationaryMean, integral_mul_const]
    linarith only [hmono, e, hE2, ha4]
  -- the moments
  have hm2 : ∀ y, ∫ b, moment η r b y ^ 2 ∂μ ≤ 25 * M := by
    intro y
    have hi : Integrable (fun b => moment η r b y ^ 2) μ := by
      obtain ⟨Cm, hCm⟩ := nm.bdd
      refine Integrable.of_bound ((nm.meas.comp (measurable_prodMk_right (y := y))).pow_const
        2).aestronglyMeasurable (Cm ^ 2) (ae_of_all _ fun b => ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hCm b y) 2
    have h1 : ENNReal.ofReal (∫ b, moment η r b y ^ 2 ∂μ) ≤ ENNReal.ofReal (25 * M) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun b => sq_nonneg _),
        ENNReal.ofReal_mul (by norm_num)]
      refine le_trans ?_ (mul_le_mul_right (hM y) _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun b => ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (moment_sq_le _ _ _ _)
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by norm_num) (zero_le_one.trans hM1))).1 h1
  -- the small sets
  have hsmall : ∀ (ν : Measure Plane) [IsProbabilityMeasure ν],
      ∫ a, energyRoot η r p a.1 a.2 ^ 2 ∂(μ.prod ν) ≤ 12 * (1 + D) →
      ∀ S : Set Drift,
        ∫ a in S ×ˢ univ, fieldBound η r p a.1 a.2 ∂(μ.prod ν) ≤
          μ.real S ^ (1 / 4 : ℝ) * (M * A) := by
    intro ν _ hW S
    obtain ⟨Cm, hCm⟩ := nm.bdd
    obtain ⟨Cw, hCw⟩ := nw.bdd
    have hm2' : ∫ a, moment η r a.1 a.2 ^ 2 ∂(μ.prod ν) ≤ 25 * M := by
      have hi : Integrable (fun a : Drift × Plane => moment η r a.1 a.2 ^ 2) (μ.prod ν) :=
        Integrable.of_bound (nm.meas.pow_const 2).aestronglyMeasurable (Cm ^ 2)
          (ae_of_all _ fun a => by
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hCm _ _) 2)
      rw [integral_prod_symm _ hi]
      refine (integral_mono hi.integral_prod_right (integrable_const (25 * M)) hm2).trans ?_
      simp
    have h := setIntegral_small (ν := μ.prod ν) (m := fun a => moment η r a.1 a.2)
      (w := fun a => energyRoot η r p a.1 a.2) nm.meas nw.meas
      (fun a => hCm a.1 a.2) (fun a => hCw a.1 a.2) (fun a => hm0 _ _) hM1 hm2' hW
      (S ×ˢ univ)
    rw [measureReal_prod_prod, probReal_univ, mul_one] at h
    refine h.trans (le_of_eq ?_)
    rw [hA]; ring
  have hWc : ∫ a, energyRoot η r p a.1 a.2 ^ 2 ∂(μ.prod cellMeasure) ≤ 12 * (1 + D) := by
    rw [← nw2.mean_eq]
    linarith only [hw2, hD0]
  have hWs : ∫ a, energyRoot η r p a.1 a.2 ^ 2 ∂(μ.prod (sqMeasure x r)) ≤ 12 * (1 + D) := by
    have h1 := square_mean (x := x) hSq hQ hr nw2 nw2 fun b y => by
      rw [abs_of_nonneg (sq_nonneg _)]
    have h2 := (le_abs_self _).trans h1
    have h3 : D / r ≤ D := div_le_self hD0 hr
    have h4 := mul_le_mul h3 hw2 (hn0 _ fun _ _ => sq_nonneg _) hD0
    linarith only [h2, h4, hw2]
  have hBm : stationaryMean μ (fieldBound η r p) ≤ M * A := by
    have h := hsmall cellMeasure hWc univ
    rw [univ_prod_univ, Measure.restrict_univ, probReal_univ, Real.one_rpow, one_mul] at h
    rwa [nB.mean_eq]
  have hBm0 : 0 ≤ stationaryMean μ (fieldBound η r p) :=
    hn0 _ fun b y => add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))) (hm0 b y)
  -- one field
  have hγ0 : 0 ≤ μ.real Gᶜ ^ (1 / 4 : ℝ) := Real.rpow_nonneg measureReal_nonneg _
  have hγr : 0 ≤ 1 / r := one_div_nonneg.2 hr0.le
  have hDr : 0 ≤ D / r := div_nonneg hD0 hr0.le
  have hfield : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (F : Drift → Plane → E),
      Nice F → (∀ b y, ‖F b y‖ ≤ fieldBound η r p b y) →
      ‖(∫ a, F a.1 a.2 ∂(μ.prod (sqMeasure x r))) - stationaryMean μ F‖ ≤
        D / r * stationaryMean μ (fieldBound η r p) →
      ‖(∫ b in G, (⨍ y in openSquare x r, F b y) ∂μ) - stationaryMean μ F‖ ≤
        ((D + 1) * A + 4 * D + 1) * γ := by
    intro E _ _ _ _ _ _ F hF hFB hmain
    have hFi : Integrable (fun a : Drift × Plane => F a.1 a.2) (μ.prod (sqMeasure x r)) :=
      hF.integrable _
    have hBi : Integrable (fun a : Drift × Plane => fieldBound η r p a.1 a.2)
        (μ.prod (sqMeasure x r)) := nB.integrable _
    have e : (fun b => ⨍ y in openSquare x r, F b y) =
        fun b => ∫ y, F b y ∂(sqMeasure x r) :=
      funext fun b => (integral_sqMeasure x r (F b)).symm
    have hall : ∫ b, (⨍ y in openSquare x r, F b y) ∂μ =
        ∫ a, F a.1 a.2 ∂(μ.prod (sqMeasure x r)) := by
      rw [e]
      exact (integral_prod _ hFi).symm
    have hcompl : ∫ b in Gᶜ, (⨍ y in openSquare x r, F b y) ∂μ =
        ∫ a in Gᶜ ×ˢ univ, F a.1 a.2 ∂(μ.prod (sqMeasure x r)) := by
      rw [e, setIntegral_prod _ hFi.integrableOn]
      simp only [Measure.restrict_univ]
    have hFa : Integrable (fun b => ⨍ y in openSquare x r, F b y) μ :=
      integrable_average hF μ x r
    have hsplit := integral_add_compl hG hFa
    have h1 : ‖∫ b in Gᶜ, (⨍ y in openSquare x r, F b y) ∂μ‖ ≤
        μ.real Gᶜ ^ (1 / 4 : ℝ) * (M * A) := by
      rw [hcompl]
      refine (norm_integral_le_of_norm_le hBi.integrableOn
        (ae_of_all _ fun a => hFB a.1 a.2)).trans ?_
      exact hsmall (sqMeasure x r) hWs Gᶜ
    have h2 : ‖(∫ b, (⨍ y in openSquare x r, F b y) ∂μ) - stationaryMean μ F‖ ≤
        D / r * (M * A) := by
      rw [hall]
      exact hmain.trans (mul_le_mul_of_nonneg_left hBm hDr)
    have e2 : (∫ b in G, (⨍ y in openSquare x r, F b y) ∂μ) - stationaryMean μ F =
        ((∫ b, (⨍ y in openSquare x r, F b y) ∂μ) - stationaryMean μ F) -
          ∫ b in Gᶜ, (⨍ y in openSquare x r, F b y) ∂μ := by
      rw [← hsplit]; abel
    rw [e2]
    refine (norm_sub_le _ _).trans ((add_le_add h2 h1).trans ?_)
    have h3 : D / r * (M * A) + μ.real Gᶜ ^ (1 / 4 : ℝ) * (M * A) =
        (D * (1 / r) + μ.real Gᶜ ^ (1 / 4 : ℝ)) * A * M := by ring
    have h4 : D * (1 / r) + μ.real Gᶜ ^ (1 / 4 : ℝ) ≤
        (D + 1) * (1 / r + μ.real Gᶜ ^ (1 / 4 : ℝ)) := by
      linarith only [mul_nonneg hD0 hγ0, hγr]
    have h5 : 0 ≤ (1 / r + μ.real Gᶜ ^ (1 / 4 : ℝ)) * M :=
      mul_nonneg (add_nonneg hγr hγ0) (zero_le_one.trans hM1)
    rw [h3]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hA0.le)
      (zero_le_one.trans hM1)).trans ?_
    have h6 : (D + 1) * A ≤ (D + 1) * A + 4 * D + 1 := by linarith only [hD0]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h6 h5)
    ring
  -- vector fields
  have hvec : ∀ F : Drift → Plane → Plane, Nice F → (∀ b y, ‖F b y‖ ≤ fieldBound η r p b y) →
      ‖(∫ b in G, (⨍ y in openSquare x r, F b y) ∂μ) - stationaryMean μ F‖ ≤
        ((D + 1) * A + 4 * D + 1) * γ := by
    intro F hF hFB
    refine hfield F hF hFB ?_
    set Δ := (∫ a, F a.1 a.2 ∂(μ.prod (sqMeasure x r))) - stationaryMean μ F with hΔ
    have hR : 0 ≤ D / r * stationaryMean μ (fieldBound η r p) := mul_nonneg hDr hBm0
    rcases eq_or_ne Δ 0 with h0 | h0
    · rw [h0, norm_zero]; exact hR
    set v := ‖Δ‖⁻¹ • Δ with hv
    have hvn : ‖v‖ = 1 := norm_smul_inv_norm h0
    have h1 := square_mean (x := x) hSq hQ hr (hF.inner (Nice.const v)) nB fun b y => by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hvn, mul_one]
      exact hFB b y
    have hFi : Integrable (fun a : Drift × Plane => F a.1 a.2) (μ.prod (sqMeasure x r)) :=
      hF.integrable _
    have e1 : ∫ a, ⟪F a.1 a.2, v⟫ ∂(μ.prod (sqMeasure x r)) =
        ⟪∫ a, F a.1 a.2 ∂(μ.prod (sqMeasure x r)), v⟫ := by
      rw [real_inner_comm, ← integral_inner (𝕜 := ℝ) hFi v]
      exact integral_congr_ae (ae_of_all _ fun a => real_inner_comm _ _)
    have e2 : ⟪Δ, v⟫ = ‖Δ‖ := by
      rw [hv, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have := norm_ne_zero_iff.2 h0
      field_simp
    rw [e1, hF.mean_inner, ← inner_sub_left, ← hΔ, e2, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1
  have hsca : ∀ F : Drift → Plane → ℝ, Nice F → (∀ b y, |F b y| ≤ fieldBound η r p b y) →
      |(∫ b in G, (⨍ y in openSquare x r, F b y) ∂μ) - stationaryMean μ F| ≤
        ((D + 1) * A + 4 * D + 1) * γ := fun F hF hFB =>
    hfield F hF hFB (square_mean (x := x) hSq hQ hr hF nB hFB)
  have hpt : ∀ (b : Drift) y, ‖flux (density η b r) (stream η b r) (positionGrad η b r p) y‖ ≤
        fieldBound η r p b y ∧ ‖positionGrad η b r p y‖ ≤ fieldBound η r p b y ∧
      ‖meanShift η b r p y • residual η b r y‖ ≤ fieldBound η r p b y ∧
      |density η b r y - 1| ≤ fieldBound η r p b y ∧
      |stream η b r y| ≤ fieldBound η r p b y := fun b y =>
    field_bounds (hρ0 b y) hr0
  -- the two energies
  have hupper : ∀ F : Drift → Plane → ℝ, Nice F → (∀ b y, 0 ≤ F b y) → ∀ K : ℝ,
      stationaryMean μ F ≤ K → K ≤ 4 →
      ∫ b, (⨍ y in openSquare x r, F b y) ∂μ ≤
        stationaryMean μ F + ((D + 1) * A + 4 * D + 1) / r := by
    intro F hF h0 K hK hK4
    have hFi : Integrable (fun a : Drift × Plane => F a.1 a.2) (μ.prod (sqMeasure x r)) :=
      hF.integrable _
    have e : (fun b => ⨍ y in openSquare x r, F b y) =
        fun b => ∫ y, F b y ∂(sqMeasure x r) :=
      funext fun b => (integral_sqMeasure x r (F b)).symm
    have hall : ∫ b, (⨍ y in openSquare x r, F b y) ∂μ =
        ∫ a, F a.1 a.2 ∂(μ.prod (sqMeasure x r)) := by
      rw [e]
      exact (integral_prod _ hFi).symm
    have h1 := (le_abs_self _).trans (square_mean (x := x) hSq hQ hr hF hF fun b y => by
      rw [abs_of_nonneg (h0 b y)])
    rw [hall]
    have h2 : D / r * stationaryMean μ F ≤ D / r * 4 :=
      mul_le_mul_of_nonneg_left (hK.trans hK4) (div_nonneg hD0 hr0.le)
    have h3 : D / r * 4 ≤ ((D + 1) * A + 4 * D + 1) / r := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hr0.le
      have : 0 ≤ (D + 1) * A := mul_nonneg (add_nonneg hD0 zero_le_one) hA0.le
      linarith only [this]
    linarith only [h1, h2, h3]
  refine ⟨hvec _ h.fluxNice fun b y => (hpt b y).1, hvec _ h.grad fun b y => (hpt b y).2.1,
    hvec _ (h.shift.smul h.res) fun b y => (hpt b y).2.2.1,
    hsca _ (h.rho.sub (Nice.const 1)) fun b y => (hpt b y).2.2.2.1,
    hsca _ h.stream fun b y => (hpt b y).2.2.2.2,
    hupper _ nE (fun b y => mul_nonneg (hρ0 b y).le (sq_nonneg _)) 2 hE2 (by norm_num),
    hupper _ nq (fun b y => sq_nonneg _) 4 ha4 le_rfl⟩

end PlanarDrift
