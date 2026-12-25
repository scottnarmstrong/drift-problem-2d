module

public import PlanarDrift.Proofs.Density.Octave.Smoothing
public import PlanarDrift.Proofs.Density.Octave.Spectrum

/-! Target `Density.OctaveVariance.Stmt`, Step 3 of the proof of Lemma 9.2, §9.1. The
average of the variance over a unit cell is expanded with the moments of `γ`, by `correlation_le`.
-/

public section

open MeasureTheory Set Metric ProbabilityTheory Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensOctave

lemma variance_sub_le {μ : Measure Drift} [IsProbabilityMeasure μ] {X Y : Drift → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[fun b => X b - Y b; μ] ≤ 2 * Var[X; μ] + 2 * Var[Y; μ] := by
  have h1 := variance_fun_sub hX hY
  have h2 := variance_fun_add hX hY
  have h3 := variance_nonneg (fun b => X b + Y b) μ
  linarith

/-- The average over the unit cell of the variance of `∫ Υ φ(· - a - t)`, §9.1. -/
lemma integral_variance_le {μ : Measure Drift} [IsProbabilityMeasure μ] {η ℓ : ℝ}
    (hS : SmearFacts μ η ℓ) (h3 : Integrable fun z => ‖z‖ ^ 3 * |smearedCov μ η ℓ z|)
    {φ : Plane → ℝ} {ρ : ℝ} {A : ℕ → ℝ} (hφ : Bump φ ρ A) (hρ : 0 ≤ ρ) (a : Plane) :
    IntegrableOn (fun t => Var[fun b : Drift =>
        ∫ y, smearedDivergence η b ℓ y * φ (y - a - t); μ]) unitCell ∧
      ∫ t in unitCell, Var[fun b : Drift => ∫ y, smearedDivergence η b ℓ y * φ (y - a - t); μ] ≤
        η ^ 2 * runningStrength μ η ℓ * (∫ p, ‖∇ φ p‖ ^ 2) +
          2 * A 1 * A 2 * (Real.pi * ρ ^ 2) * ∫ z, ‖z‖ ^ 3 * |smearedCov μ η ℓ z| := by
  obtain ⟨M, hM⟩ := hS.bounded
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hc := hφ.test.continuous
  have hφi : Integrable φ := hc.integrable_of_hasCompactSupport hφ.test.compact
  set g : Plane → ℝ := fun p => φ (p - a) with hg
  have hgc : Continuous g := hc.comp (continuous_sub_right a)
  have hgi : Integrable g := hφi.comp_sub_right a
  have eg (y t : Plane) : φ (y - a - t) = g (y - t) := by
    simp only [hg]; congr 1; abel
  simp only [eg]
  have hWm : Measurable (Function.uncurry fun (b : Drift) (t : Plane) =>
      ∫ y, smearedDivergence η b ℓ y * g (y - t)) := by
    have h : Measurable fun p : (Drift × Plane) × Plane =>
        smearedDivergence η p.1.1 ℓ p.2 * g (p.2 - p.1.2) :=
      (hS.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hgc.measurable.comp (measurable_snd.sub (measurable_snd.comp measurable_fst)))
    exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))).measurable
  have hWb (b : Drift) (t : Plane) :
      |∫ y, smearedDivergence η b ℓ y * g (y - t)| ≤ M * ∫ y, ‖g y‖ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hgi.comp_sub_right t).norm.const_mul M)
      (.of_forall fun y => ?_)).trans (le_of_eq ?_)
    · rw [norm_mul]
      gcongr
      exact hM b y
    · rw [integral_const_mul, integral_sub_right_eq_self (fun y => ‖g y‖)]
  have hvar (t : Plane) : Var[fun b : Drift => ∫ y, smearedDivergence η b ℓ y * g (y - t); μ] =
      cov[fun b : Drift => ∫ y, smearedDivergence η b ℓ y * g (y - t),
        fun b : Drift => ∫ y, smearedDivergence η b ℓ y * g (y - t); μ] :=
    (covariance_self (hWm.comp (measurable_id.prodMk measurable_const)).aemeasurable).symm
  simp only [hvar]
  constructor
  · refine Integrable.of_bound (C := (2 * (M * ∫ y, ‖g y‖)) ^ 2) ?_ (.of_forall fun t =>
      abs_cov_le_sq (fun b => hWb b t) fun b => hWb b t)
    exact ((measurable_cov (μ := μ) hWm hWm).comp
      (measurable_id.prodMk measurable_id)).aestronglyMeasurable
  · rw [integral_cov_pairing hS.measurable hS.measurable hM hM hS.periodic hgc.measurable
      hgc.measurable hgi hgi, ← smearedCov_eq_avgCov, Measure.volume_eq_prod,
      ← integral_add_right_eq_self _ ((a, a) : Plane × Plane)]
    simp only [hg, Prod.fst_add, Prod.snd_add, add_sub_cancel_right, add_sub_add_right_eq_sub]
    refine correlation_le hφ hρ ?_ hS.integrable hS.integral_eq_zero hS.integral_sq h3
    rw [smearedCov_eq_avgCov]
    exact measurable_avgCov hS.measurable hS.measurable

/-- Lemma 9.2, the variance, §9.1. -/
theorem _root_.PlanarDrift.Density.OctaveVariance.proof_of (hK : Density.Kill.Stmt)
    (hR : Density.Ring.Stmt) (hC : Model.Continuous.Stmt) (hG : Gauge.Residual.Stmt)
    (hP : Covariance.Pointwise.Stmt) (hV : Covariance.Stmt) (hF : Flow.Running.Stmt) :
    Density.OctaveVariance.Stmt := by
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  have hpi := Real.pi_pos
  obtain ⟨D, P₁, hD, h1⟩ := exists_moments hK hR hC hG hP hV μ hμ 3
  obtain ⟨P₂, h2⟩ := exists_flow hF hμ
  obtain ⟨B, hB, hb⟩ := exists_bumps hR
  have hB0 : 0 < B := by linarith
  have h3 : UnderInduction μ Q P₁ fun Cst _ η _ => ∀ r, coupling η Q r ≤ 1 ∧
      2 * coupling η Q r ^ (1 / 20 : ℝ) ≤ 1 ∧
      100 * Real.pi * B * √Cst * coupling η Q r ^ (1 / 20 : ℝ) ≤ 1 ∧
      16 * Real.pi * B ^ 2 * D * Cst * Real.log (coupling η Q r)⁻¹ ^ 5 *
        coupling η Q r ^ (1 / 20 : ℝ) ≤ coupling η Q r ^ (0 : ℝ) ∧
      16 * Real.pi * B * √Cst * coupling η Q r ^ (9 / 20 : ℝ) ≤ 1 :=
    underInduction_eventually (p := fun Cst _ g => g ≤ 1 ∧ 2 * g ^ (1 / 20 : ℝ) ≤ 1 ∧
      100 * Real.pi * B * √Cst * g ^ (1 / 20 : ℝ) ≤ 1 ∧
      16 * Real.pi * B ^ 2 * D * Cst * Real.log g⁻¹ ^ 5 * g ^ (1 / 20 : ℝ) ≤ g ^ (0 : ℝ) ∧
      16 * Real.pi * B * √Cst * g ^ (9 / 20 : ℝ) ≤ 1) hQ fun Cst _ _ =>
      (eventually_le one_pos).and ((eventually_const_mul_rpow_le _ (by norm_num) one_pos).and
        ((eventually_const_mul_rpow_le _ (by norm_num) one_pos).and
        ((eventually_log_pow_mul_rpow_le _ 5 (by norm_num)).and
          (eventually_const_mul_rpow_le _ (by norm_num) one_pos))))
  refine ⟨4 * (2 * (128 * Real.pi ^ 2 * B ^ 2 + 1) + 2), max P₁ (max P₂ (max P₁ P₁)),
    (h1.and (h2.and (h3.and underInduction_self))).mono le_rfl ?_⟩
  intro Cst P η R _ hη _ ⟨hX, hY, hg, hCst, _, hI⟩ ℓ K s ho a
  obtain ⟨hg1, hgK, hgE, hgL, hgM⟩ := hg ℓ
  have hg0 := coupling_pos hη hQ ℓ
  obtain ⟨hℓ, -, hs⟩ := octave_bounds hη hQ hg1 ho
  have hℓ1 := hℓ.1
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ1
  have hIℓ := hI ℓ hℓ
  obtain ⟨hā, hq⟩ := hY ℓ hℓ
  obtain ⟨hS, hi3, hm3⟩ := hX ℓ hℓ
  have hK1 := ho.factor.1
  have hK2 := ho.factor.2
  have hℓg := ho.coupling_inv_le
  set g := coupling η Q ℓ
  set σ := runningDiffusivity μ η ℓ
  have hσ0 : 0 < σ := by linarith only [hā.1]
  have hσ2 : σ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hσ0 two_pos]; linarith only [hā.1]
  -- the power `h = g^{1/20}`
  set h := g ^ (1 / 20 : ℝ) with hh
  have hh0 : 0 < h := by positivity
  have eh : g ^ (-(1 / 20) : ℝ) = h⁻¹ := Real.rpow_neg hg0.le _
  rw [eh] at hK1 hK2
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK1
  have hKi : 1 / K ≤ 2 * h := by
    rw [div_le_iff₀ hK0]
    calc (1 : ℝ) = 2 * h * (1 / 2 * h⁻¹) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hK1 (by positivity)
  have hK1' : 1 ≤ K := by
    have := hKi.trans hgK
    rwa [div_le_one hK0] at this
  have hℓi : 1 / ℓ ≤ h := by
    have h4 : 1 / ℓ ≤ g := by
      rw [one_div]
      exact inv_le_of_inv_le₀ hg0 hℓg
    refine h4.trans ?_
    calc g = g ^ (1 : ℝ) := (Real.rpow_one g).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hg0 hg1 (by norm_num)
  have hsℓ : ℓ ≤ s := by rw [ho.eq]; exact le_mul_of_one_le_left hℓ0.le hK1'
  have hls : ℓ / s = 1 / K := by rw [ho.eq]; field_simp
  obtain ⟨b1, -⟩ := hb s hs
  obtain ⟨-, b2⟩ := hb ℓ hℓ0
  obtain ⟨-, r1, -, r2, r3, -⟩ := hR.1 ℓ hℓ0
  set φ := ringPotential s
  -- the variable without the factor
  set V : Drift → ℝ := fun b => ∫ x, ⟪residual η b ℓ x, ∇ φ (x - a)⟫ with hVdef
  have hGc : Continuous fun x => ∇ φ (x - a) := b1.continuous_grad.comp (continuous_sub_right a)
  have hGl : ∫⁻ x, ‖∇ φ (x - a)‖ₑ ≤ ENNReal.ofReal (B / s ^ 1 * (Real.pi * (2 * s) ^ 2)) :=
    lintegral_enorm_le_of_ball (by positivity) a (fun x hx => b1.grad_zero_of _ hx)
      fun x => b1.grad_le _
  have hGi : Integrable fun x => ∇ φ (x - a) :=
    ⟨hGc.aestronglyMeasurable, hGl.trans_lt ENNReal.ofReal_lt_top⟩
  have hVL : MemLp V 2 μ := memLp_pairing hC hη.le hℓ0 hIℓ hGc hGi
  have esq : √(Cst * g) = √Cst * √g := Real.sqrt_mul (by linarith) g
  have hVn : eLpNorm V 2 μ ≤ ENNReal.ofReal (√(Cst * g) * (4 * Real.pi * B * K)) := by
    refine (eLpNorm_pairing_le hC hη.le hℓ0 hIℓ hGc).trans ?_
    refine (mul_le_mul_right hGl _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    change √(Cst * g) / ℓ * _ = _
    rw [ho.eq]; field_simp
    ring
  have hZ : octaveTerm μ η ℓ s a = fun b => (-σ⁻¹) * V b := by
    funext b
    rw [octaveTerm, neg_mul]
  rw [hZ]
  refine ⟨hVL.const_mul _, ?_, ?_⟩
  · -- the mean, §9.3
    have e1 : (∫ b, V b ∂μ) ^ 2 ≤ (√(Cst * g) * (4 * Real.pi * B * K)) ^ 2 := by
      have e2 := variance_nonneg V μ
      rw [variance_eq_sub hVL] at e2
      have e3 := integral_sq_le_of_eLpNorm hVL (by positivity) hVn
      simp only [Pi.pow_apply] at e2
      linarith only [e2, e3]
    have e5 : |∫ b, V b ∂μ| ≤ √(Cst * g) * (4 * Real.pi * B * K) :=
      abs_le_of_sq_le_sq e1 (by positivity)
    rw [integral_const_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hσ0)]
    have e6 : √g * h⁻¹ = g ^ (9 / 20 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← eh, ← Real.rpow_add hg0]; norm_num
    calc _ ≤ 2 * (√(Cst * g) * (4 * Real.pi * B * (2 * h⁻¹))) := by
          exact mul_le_mul hσ2 (e5.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hK2 (by positivity)) (Real.sqrt_nonneg _)))
            (abs_nonneg _) zero_le_two
      _ = 16 * Real.pi * B * √Cst * (√g * h⁻¹) := by rw [esq]; ring
      _ ≤ 1 := by rw [e6]; exact hgM
  -- the variance
  set W : Plane → Drift → ℝ := fun t b => ∫ y, smearedDivergence η b ℓ y * φ (y - a - t) with hW
  set E : Plane → Drift → ℝ := fun t b =>
    ∫ x, ⟪residual η b ℓ x, smoothError φ (ringDensity ℓ) a t x⟫ with hE
  obtain ⟨Cr, hCr⟩ := hG (η * ℓ)
  have hres (b : Drift) := hCr η ℓ b hη.le hℓ0 le_rfl b.measurable_coe b.norm_value_le
  have hVW (t : Plane) : V = fun b => E t b - W t b := by
    funext b
    have := integral_smeared_mul b1 b2 (hres b).1.continuous (fun x => ((hres b).2.1 x).1) a t
    simp only [hVdef, hW, hE]
    linarith only [this]
  have hEb (t : Plane) (ht : ‖t‖ ≤ 2) : MemLp (E t) 2 μ ∧ Var[E t; μ] ≤ g := by
    have hEc := continuous_smoothError b1 b2 a t
    have hn := norm_smoothError_le b1 b2 r1 r2 (fun y => r3 _ _ (norm_neg y)) hℓ0.le
      (by positivity) (by positivity) (a := a) ht
    have hEl : ∫⁻ x, ‖smoothError φ (ringDensity ℓ) a t x‖ₑ ≤
        ENNReal.ofReal ((B / s ^ 3 * ℓ ^ 2 + 2 * (B / s ^ 2)) *
          (Real.pi * (2 * s + ℓ + 2) ^ 2)) :=
      lintegral_enorm_le_of_ball (by positivity) a (fun x hx => (hn x).2 hx) fun x => (hn x).1
    have hEi : Integrable (smoothError φ (ringDensity ℓ) a t) :=
      ⟨hEc.aestronglyMeasurable, hEl.trans_lt ENNReal.ofReal_lt_top⟩
    have hEL : MemLp (E t) 2 μ := memLp_pairing hC hη.le hℓ0 hIℓ hEc hEi
    have hEn : eLpNorm (E t) 2 μ ≤ ENNReal.ofReal √g := by
      refine (eLpNorm_pairing_le hC hη.le hℓ0 hIℓ hEc).trans ?_
      refine (mul_le_mul_right hEl _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      change √(Cst * g) / ℓ * _ ≤ _
      have h5s : 2 * s + ℓ + 2 ≤ 5 * s := by linarith only [hsℓ, hℓ1]
      calc _ ≤ √(Cst * g) / ℓ * ((B / s ^ 3 * ℓ ^ 2 + 2 * (B / s ^ 2)) *
            (Real.pi * (5 * s) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) h5s 2) hpi.le) (by positivity)) (by positivity)
        _ = 25 * Real.pi * B * √(Cst * g) * (ℓ / s + 2 * (1 / ℓ)) := by field_simp; ring
        _ ≤ 25 * Real.pi * B * √(Cst * g) * (2 * h + 2 * h) := by
            rw [hls]
            exact mul_le_mul_of_nonneg_left
              (add_le_add hKi (mul_le_mul_of_nonneg_left hℓi zero_le_two)) (by positivity)
        _ = 100 * Real.pi * B * √Cst * h * √g := by rw [esq]; ring
        _ ≤ 1 * √g := mul_le_mul_of_nonneg_right hgE (Real.sqrt_nonneg _)
        _ = √g := one_mul _
    refine ⟨hEL, (variance_le_expectation_sq hEL.aestronglyMeasurable).trans ?_⟩
    have := integral_sq_le_of_eLpNorm hEL (Real.sqrt_nonneg g) hEn
    rwa [Real.sq_sqrt hg0.le] at this
  have hcell (t : Plane) (ht : t ∈ unitCell) : Var[V; μ] ≤ 2 * g + 2 * Var[W t; μ] := by
    obtain ⟨e1, e2⟩ := hEb t (BgMean.norm_le_of_mem_unitCell ht)
    have e3 : MemLp (W t) 2 μ := by
      have : W t = E t - V := by
        funext b
        have := congrFun (hVW t) b
        simp only [Pi.sub_apply]
        linarith only [this]
      rw [this]
      exact e1.sub hVL
    have e4 := variance_sub_le e1 e3
    rw [← hVW t] at e4
    linarith only [e4, e2]
  obtain ⟨v1, v2⟩ := integral_variance_le hS hi3 b1 (by positivity) a
  have v3 : Var[V; μ] ≤ 2 * g + 2 * ∫ t in unitCell, Var[W t; μ] := by
    have e1 : ∫ _ in unitCell, Var[V; μ] ≤ ∫ t in unitCell, (2 * g + 2 * Var[W t; μ]) :=
      setIntegral_mono_on (integrable_const _) ((integrable_const _).add (v1.const_mul 2))
        BgMean.measurableSet_unitCell hcell
    rw [integral_add (integrable_const _) (v1.const_mul 2),
      integral_const_mul (2 : ℝ) fun t => Var[W t; μ]] at e1
    simpa using e1
  -- the two terms of the average
  have g1 : ∫ p, ‖∇ φ p‖ ^ 2 ≤ 4 * Real.pi * B ^ 2 := by
    have i1 : Integrable ((closedBall (0 : Plane) (2 * s)).indicator fun _ => (B / s ^ 1) ^ 2) :=
      (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)
    have i2 := integral_mono_of_nonneg (μ := (volume : Measure Plane))
      (f := fun p => ‖∇ φ p‖ ^ 2) (.of_forall fun p => sq_nonneg _) i1 (.of_forall fun p => by
        by_cases hp : p ∈ closedBall (0 : Plane) (2 * s)
        · rw [indicator_of_mem hp]
          exact pow_le_pow_left₀ (norm_nonneg _) (b1.grad_le p) 2
        · rw [indicator_of_notMem hp]
          rw [mem_closedBall_zero_iff, not_le] at hp
          simp [b1.grad_zero_of p hp])
    refine i2.trans (le_of_eq ?_)
    rw [integral_indicator_const _ measurableSet_closedBall,
      volume_real_closedBall _ (by positivity), smul_eq_mul]
    field_simp
    ring
  have g2 : ∫ z, ‖z‖ ^ 3 * |smearedCov μ η ℓ z| ≤ D * Cst * g * Real.log g⁻¹ ^ 5 * ℓ := by
    refine le_of_mul_le_mul_left (hm3.trans (le_of_eq ?_)) (by positivity : 0 < ℓ ^ 2)
    ring
  have hlog : 0 ≤ Real.log g⁻¹ := Real.log_nonneg ((one_le_inv₀ hg0).2 hg1)
  have v4 : ∫ t in unitCell, Var[W t; μ] ≤ (128 * Real.pi ^ 2 * B ^ 2 + 1) * g := by
    refine v2.trans ?_
    have i0 : 0 ≤ ∫ p, ‖∇ φ p‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    calc _ ≤ 32 * Real.pi * g * (4 * Real.pi * B ^ 2) + 2 * (B / s ^ 1) * (B / s ^ 2) *
          (Real.pi * (2 * s) ^ 2) * (D * Cst * g * Real.log g⁻¹ ^ 5 * ℓ) :=
        add_le_add (mul_le_mul hq g1 i0 (by positivity))
          (mul_le_mul_of_nonneg_left g2 (by positivity))
      _ = 128 * Real.pi ^ 2 * B ^ 2 * g +
          8 * Real.pi * B ^ 2 * D * Cst * Real.log g⁻¹ ^ 5 * (ℓ / s) * g := by
          field_simp; ring
      _ ≤ 128 * Real.pi ^ 2 * B ^ 2 * g +
          8 * Real.pi * B ^ 2 * D * Cst * Real.log g⁻¹ ^ 5 * (2 * h) * g := by
          rw [hls]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hKi (by positivity)) hg0.le)
      _ = 128 * Real.pi ^ 2 * B ^ 2 * g +
          (16 * Real.pi * B ^ 2 * D * Cst * Real.log g⁻¹ ^ 5 * h) * g := by ring
      _ ≤ 128 * Real.pi ^ 2 * B ^ 2 * g + 1 * g := by
          rw [Real.rpow_zero] at hgL
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hgL hg0.le)
      _ = _ := by ring
  rw [variance_const_mul]
  have hVar := variance_nonneg V μ
  calc _ ≤ 2 ^ 2 * Var[V; μ] := by
        rw [neg_sq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 hσ0.le) hσ2 2) hVar
    _ ≤ 2 ^ 2 * (2 * g + 2 * ((128 * Real.pi ^ 2 * B ^ 2 + 1) * g)) :=
        mul_le_mul_of_nonneg_left (v3.trans (by linarith only [v4])) (sq_nonneg _)
    _ = _ := by ring

end PlanarDrift.DensOctave
