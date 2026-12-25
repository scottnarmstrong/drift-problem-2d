module

public import PlanarDrift.Proofs.Flow.ComparisonB.FreeSol
public import PlanarDrift.Proofs.Flow.ComparisonB.SourceMul
public import PlanarDrift.Proofs.Flow.Comparison.RegularSum
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! For `Flow.Difference.Stmt`, §7.7: bounds in `L²` of the square for `𝖧f` and `𝖧^U f`, the
mean of a function in the square, and the function `h = θN + (1-θ)u`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowClose

open KilledB

variable {b : Plane → Plane} {f g : Plane → ℝ} {p q : Plane → Plane} {l : ℝ}

theorem eLpNorm_le_of_lintegral {E : Type*} [NormedAddCommGroup E] {μ : Measure Plane}
    {f : Plane → E} {X : ℝ} (hX : 0 ≤ X) (hf : AEStronglyMeasurable f μ)
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (X ^ 2)) : eLpNorm f 2 μ ≤ ENNReal.ofReal X := by
  rw [← Spaces.eLpNorm_two_sq hf, ENNReal.ofReal_pow hX] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

theorem eLpNorm_eq_avgNorm (hl : 0 < l) (f : Plane → ℝ) :
    eLpNorm f 2 (volume.restrict (openSquare 0 l)) = ENNReal.ofReal l * avgNorm 2 0 l f := by
  have h0 : ENNReal.ofReal (l ^ 2)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [avgNorm, Triadic.squareMeasure_eq_smul 0 hl, eLpNorm_smul_measure_of_ne_zero h0, smul_eq_mul,
    ENNReal.ofReal_rpow_of_pos (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul hl.le]
  have : l * (l ^ 2)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal = 1 := by
    rw [show (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 by simp, ← Real.sqrt_eq_rpow, Real.sqrt_inv,
      Real.sqrt_sq hl.le, mul_inv_cancel₀ hl.ne']
  rw [this, ENNReal.ofReal_one, one_mul]

theorem eLpNorm_le_funNorm (hl : 0 < l) {X : ℝ} (h : funNorm (1 / 10) 0 l f p ≤ ENNReal.ofReal X) :
    eLpNorm f 2 (volume.restrict (openSquare 0 l)) ≤ ENNReal.ofReal (l * X) := by
  rw [eLpNorm_eq_avgNorm hl, ENNReal.ofReal_mul hl.le]
  gcongr
  exact le_self_add.trans h

/-- The bounds of `𝖧f` and of `𝖧^U f` in `L²` of the square `U` with side `l`. -/
theorem exists_free_bounds : ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ ∀ (σ c l X : ℝ) (b : Plane → Plane)
    (f : Plane → ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ c → c ≤ c₀ → 0 < l → 0 ≤ X → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → Measurable f →
    (∫⁻ y, ENNReal.ofReal (Real.exp (-(c * ‖y‖))) * ‖f y‖ₑ ^ 2 ≤ ENNReal.ofReal (X ^ 2) →
      eLpNorm (resolventMean 0 b (√σ) f) 2 (volume.restrict (openSquare 0 l)) ≤
        ENNReal.ofReal (C * Real.exp (c * l) * X)) ∧
    (MemLp f 2 (volume.restrict (openSquare 0 l)) →
      eLpNorm f 2 (volume.restrict (openSquare 0 l)) ≤ ENNReal.ofReal X →
      eLpNorm (killedMean (openSquare 0 l) 0 b (√σ) f) 2 (volume.restrict (openSquare 0 l)) ≤
        ENNReal.ofReal (C * Real.exp (c * l) * X)) := by
  obtain ⟨C, c₀, hC, hc₀, H⟩ := exists_weighted
  refine ⟨C + 1, c₀, by linarith, hc₀, fun σ c l X b f hσ hc hcc hl hX hb hb1 hf => ?_⟩
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hr : 0 < √σ := Real.sqrt_pos.2 hσ0
  have hUo := LocalSpace.isOpen_square 0 l
  have hUm := hUo.measurableSet
  have hE : 1 ≤ Real.exp (c * l) := Real.one_le_exp (by positivity)
  have key : ∀ F : Plane → ℝ, Measurable F →
      ∫⁻ y, ENNReal.ofReal (Real.exp (-(c * ‖y‖))) * ‖F y‖ₑ ^ 2 ≤ ENNReal.ofReal (X ^ 2) →
      ∫⁻ x in openSquare 0 l, (∫⁻ y, ‖F y‖ₑ ∂resolventLaw 0 b (√σ) x) ^ 2 ≤
        ENNReal.ofReal (((C + 1) * Real.exp (c * l) * X) ^ 2) := fun F hF h => by
    refine (H σ c l b F hσ hc hcc hF.aestronglyMeasurable).trans ((mul_le_mul_right h _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow]
    have h1 : C * Real.exp (c * l) ≤ ((C + 1) * Real.exp (c * l)) ^ 2 := by
      have h2 : 1 ≤ (C + 1) * Real.exp (c * l) := by nlinarith
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg X)
  refine ⟨fun h => ?_, fun hfU h => ?_⟩
  · refine eLpNorm_le_of_lintegral (by positivity) (aesm_freeMean b _ hf).aestronglyMeasurable
      (le_trans (lintegral_mono fun x => ?_) (key f hf h))
    gcongr
    exact enorm_integral_le_lintegral_enorm _
  · have h1 : ∫⁻ y, ENNReal.ofReal (Real.exp (-(c * ‖y‖))) * ‖(openSquare 0 l).indicator f y‖ₑ ^ 2 ≤
        ENNReal.ofReal (X ^ 2) := by
      calc _ ≤ ∫⁻ y, (openSquare 0 l).indicator (fun y => ‖f y‖ₑ ^ 2) y := by
            refine lintegral_mono fun y => ?_
            by_cases hy : y ∈ openSquare 0 l
            · simp only [indicator_of_mem hy]
              refine mul_le_of_le_one_left' ?_
              rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
              have := norm_nonneg y
              nlinarith
            · simp [indicator_of_notMem hy]
        _ = ∫⁻ y in openSquare 0 l, ‖f y‖ₑ ^ 2 := lintegral_indicator hUm _
        _ = eLpNorm f 2 (volume.restrict (openSquare 0 l)) ^ 2 :=
            (Spaces.eLpNorm_two_sq hfU.aestronglyMeasurable).symm
        _ ≤ ENNReal.ofReal X ^ 2 := pow_le_pow_left' h 2
        _ = _ := (ENNReal.ofReal_pow hX 2).symm
    refine eLpNorm_le_of_lintegral (by positivity)
      ((exists_killed_sol hUo hb hb1 0 hr hfU).1.aestronglyMeasurable hUm)
      (le_trans (lintegral_mono fun x => ?_) (key _ (hf.indicator hUm) h1))
    gcongr
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have h0 : killedLaw (openSquare 0 l) 0 b (√σ) x (openSquare 0 l)ᶜ = 0 := by
      rw [killedLaw, Measure.smul_apply, killedGreen_compl Killed.Solves.proof hUo
        (.inl (by positivity)) hb hb1 x, smul_zero]
    refine (lintegral_congr_ae ?_).trans_le
      (lintegral_mono' (killedLaw_le_resolventLaw _ _ x) le_rfl)
    filter_upwards [mem_ae_iff.2 h0] with y hy
    rw [indicator_of_mem hy]

/-- The mean over the square is at most the norm of `L²`. -/
theorem abs_average_le (hl : 0 < l) (hf : MemLp f 2 (volume.restrict (openSquare 0 l))) {X : ℝ}
    (hX : 0 ≤ X) (h : avgNorm 2 0 l f ≤ ENNReal.ofReal X) : |⨍ y in openSquare 0 l, f y| ≤ X := by
  have hp := Triadic.isProbabilityMeasure_squareMeasure 0 hl
  have hf' := (Norms.memLp_squareMeasure_iff hl).2 hf
  rw [LocalSpace.setAverage_eq, ← ENNReal.ofReal_le_ofReal_iff hX, ← Real.norm_eq_abs, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ h)
  rw [← eLpNorm_one_eq_lintegral_enorm hf'.aestronglyMeasurable]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

theorem funNorm_const (hl : 0 < l) (m : ℝ) :
    funNorm (1 / 10) 0 l (fun _ => m) 0 ≤ ENNReal.ofReal |m| := by
  have hp := Triadic.isProbabilityMeasure_squareMeasure 0 hl
  rw [funNorm, show negNorm (1 / 10) 0 l (0 : Plane → Plane) = 0 from Norms.negNorm_zero _,
    mul_zero, add_zero]
  exact FlowComparison.avgNorm_le_of_forall hl aestronglyMeasurable_const (fun _ _ => le_rfl) 2

theorem funNorm_sub_le (hf : IsH1 (openSquare 0 l) f p) (hg : IsH1 (openSquare 0 l) g q) :
    funNorm (1 / 10) 0 l (fun x => f x - g x) (fun x => p x - q x) ≤
      funNorm (1 / 10) 0 l f p + funNorm (1 / 10) 0 l g q := by
  have h := LocalSpace.funNorm_add_le (s := 1 / 10) hf (LocalSpace.isH1_smul (-1) hg)
  have h2 := LocalSpace.funNorm_smul_le (1 / 10) 0 l g q (-1)
  simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at h2
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add le_rfl h2))
  congr 1
  · funext x; simp [sub_eq_add_neg]
  · funext x; simp [sub_eq_add_neg]

/-- The norm of a function of class `C¹`. -/
theorem funNorm_contDiff (hl : 1 ≤ l) (hf : ContDiff ℝ 1 f) {X : ℝ}
    (h : ∀ x ∈ openSquare 0 l, |f x| + ‖fderiv ℝ f x‖ ≤ X) :
    funNorm (1 / 10) 0 l f (∇ f) ≤ ENNReal.ofReal (2 * l * X) := by
  have hl0 : 0 < l := by linarith
  have h0 : (0 : Plane) ∈ openSquare 0 l := fun i => by simpa using hl0
  have hX : 0 ≤ X := le_trans (by positivity) (h 0 h0)
  have h1 := FlowSeries.norm_ofContDiff_le hl0 hf hX hX
    (fun x hx => le_trans (le_add_of_nonneg_right (norm_nonneg _)) (h x hx))
    (fun x hx => by
      rw [Basic.norm_gradient_eq]
      exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (h x hx))
  rw [LocalSpace.ofContDiff, LocalSpace.norm_ofH1] at h1
  rw [← ENNReal.ofReal_toReal (Norms.funNorm_ne_top hl0 (1 / 10)
    (LocalSpace.isH1_of_contDiff hf 0 l))]
  exact ENNReal.ofReal_le_ofReal (h1.trans (by nlinarith))

/-- The integral with the weight for `h = θN + (1-θ)u`. -/
theorem lintegral_mix_le {u N h : Plane → ℝ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {I : ℝ≥0∞} {c : ℝ}
    (hh : ∀ x, h x = θ * N x + (1 - θ) * u x)
    (hI : ∫⁻ x, ENNReal.ofReal (Real.exp (-(c * ‖x‖)) * (u x ^ 2 + N x ^ 2)) ≤ I) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(c * ‖x‖))) * ‖h x‖ₑ ^ 2 ≤ I ∧
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(c * ‖x‖))) * ‖u x‖ₑ ^ 2 ≤ I := by
  have e : ∀ t : ℝ, ‖t‖ₑ ^ 2 = ENNReal.ofReal (t ^ 2) := fun t => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  constructor
  all_goals
    refine le_trans (lintegral_mono fun x => ?_) hI
    rw [e, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  · rw [hh]
    have h1 := hθ.1
    have h2 : 0 ≤ 1 - θ := by linarith [hθ.2]
    have h3 : θ ≤ 1 := hθ.2
    have h4 : (θ * N x + (1 - θ) * u x) ^ 2 + θ * (1 - θ) * (N x - u x) ^ 2 =
      θ * N x ^ 2 + (1 - θ) * u x ^ 2 := by ring
    have h5 : 0 ≤ θ * (1 - θ) * (N x - u x) ^ 2 := by positivity
    nlinarith [sq_nonneg (N x), sq_nonneg (u x)]
  · linarith [sq_nonneg (N x)]

end PlanarDrift.FlowClose
