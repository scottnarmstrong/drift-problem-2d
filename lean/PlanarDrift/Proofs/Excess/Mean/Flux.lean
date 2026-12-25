module

public import PlanarDrift.Proofs.Excess.Mean.Divergence
public import PlanarDrift.Proofs.Excess.Mean.Energy
public import PlanarDrift.Proofs.Excess.Mean.Integrable
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! `Excess.MeanFlux`, (12.25), §12.4, proof §12.4, and §12.4:
`⟨𝐚∇Φ⟩ = σp + ⟨ξ𝐞⟩`, `⟨∇Φ⟩ = p`, `⟨ρ-1⟩ = ⟨k⟩ = 0`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ExcMean

/-! ### Symmetries of the means -/

section Symmetry

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ}

lemma mean_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (v : E) :
    stationaryMean μ (fun _ _ => v) = v := by
  rw [stationaryMean, ← cellMeasure_def]
  simp

lemma mean_clm {H : Drift → Plane → Plane}
    (hi : Integrable (fun a : Drift × Plane => H a.1 a.2) (μ.prod cellMeasure))
    (L : Plane →L[ℝ] Plane) :
    stationaryMean μ (fun b x => L (H b x)) = L (stationaryMean μ H) := by
  have hi' : Integrable (fun a : Drift × Plane => L (H a.1 a.2)) (μ.prod cellMeasure) :=
    L.integrable_comp hi
  have h1 : Integrable (Function.uncurry fun b x => L (H b x)) (μ.prod cellMeasure) := hi'
  have h2 : Integrable (Function.uncurry H) (μ.prod cellMeasure) := hi
  rw [stationaryMean_eq_prod h1, stationaryMean_eq_prod h2]
  exact L.integral_comp_comm hi

lemma integrable_rotate {H : Drift → Plane → Plane} (hH : Nice H) (O : Plane ≃ₗᵢ[ℝ] Plane) :
    Integrable (fun a : Drift × Plane => H a.1 (O a.2)) (μ.prod cellMeasure) := by
  obtain ⟨C, hC⟩ := hH.bdd
  have hrm : Measurable fun a : Drift × Plane => (a.1, O a.2) :=
    measurable_fst.prodMk (O.continuous.measurable.comp measurable_snd)
  exact Integrable.of_bound (hH.meas.comp hrm).aestronglyMeasurable C (ae_of_all _ fun a => hC _ _)

omit [IsProbabilityMeasure μ] in
/-- (P3): the mean does not change under a symmetry of the drift. -/
lemma mean_conj (hQ : IsDriftLaw μ Q) {H : Drift → Plane → Plane} (hH : Nice H)
    (O : Plane ≃ₗᵢ[ℝ] Plane) (hO : O '' openSquare 0 2 = openSquare 0 2) :
    stationaryMean μ (fun b x => H (Drift.conj O b) x) = stationaryMean μ H := by
  have hcm : Measurable (Drift.conj O) := (Drift.continuous_conj O).measurable
  have hm : StronglyMeasurable fun b => ∫ x, H b x ∂cellMeasure :=
    StronglyMeasurable.integral_prod_right' (f := Function.uncurry H) hH.meas.stronglyMeasurable
  have h := integral_map (μ := μ) hcm.aemeasurable (f := fun b => ∫ x, H b x ∂cellMeasure)
    hm.aestronglyMeasurable
  rw [hQ.isotropic O hO] at h
  rw [stationaryMean, stationaryMean, ← cellMeasure_def]
  exact h.symm

/-- (P1): the mean does not change under a symmetry of the point. -/
lemma mean_rotate (hQ : IsDriftLaw μ Q) {H : Drift → Plane → Plane} (hH : Nice H)
    (O : Plane ≃ₗᵢ[ℝ] Plane) (k : Fin 2 → ℤ)
    (hcell : MeasurePreserving (fun x => O x + latticePoint k) cellMeasure cellMeasure) :
    stationaryMean μ (fun b x => H b (O x)) = stationaryMean μ H := by
  set EH : Plane → Plane := fun x => ∫ b, H b x ∂μ with hEH
  have hEm : StronglyMeasurable EH :=
    StronglyMeasurable.integral_prod_left' (f := Function.uncurry H) hH.meas.stronglyMeasurable
  have hper : ∀ x, EH (x + latticePoint k) = EH x := by
    intro x
    have hsm : Measurable (Drift.shift (latticePoint k)) := (Drift.continuous_shift _).measurable
    have hfm : Measurable fun b => H b x := hH.meas.comp (measurable_prodMk_right (y := x))
    have h1 := integral_map (μ := μ) hsm.aemeasurable (f := fun b => H b x)
      hfm.aestronglyMeasurable
    rw [hQ.stationary k] at h1
    simp only [hEH, h1]
    exact integral_congr_ae (ae_of_all _ fun b => (hH.stat k b x).symm)
  have hi : Integrable (Function.uncurry fun b x => H b (O x)) (μ.prod cellMeasure) :=
    integrable_rotate hH O
  have hi' : Integrable (Function.uncurry H) (μ.prod cellMeasure) := hH.integrable cellMeasure
  rw [stationaryMean, stationaryMean, ← cellMeasure_def, integral_integral_swap hi,
    integral_integral_swap hi']
  change ∫ x, EH (O x) ∂cellMeasure = ∫ x, EH x ∂cellMeasure
  have h := integral_map (μ := cellMeasure) hcell.measurable.aemeasurable (f := EH)
    hEm.aestronglyMeasurable
  rw [hcell.map_eq] at h
  rw [h]
  exact integral_congr_ae (ae_of_all _ fun x => (hper (O x)).symm)

/-- A linear map of the plane which commutes with the two symmetries, and whose quadratic form is
`σ` on the unit circle, is `σ`. -/
lemma eq_smul_of_symmetric {T : Plane → Plane} {σ : ℝ}
    (hlin : ∀ (c : ℝ) (p q : Plane), T (c • p + q) = c • T p + T q)
    (hq : ∀ p, T (quarter p) = quarter (T p)) (hf : ∀ p, T (flip p) = flip (T p))
    (hσ : ∀ p : Plane, ‖p‖ = 1 → ⟪T p, p⟫ = σ) (p : Plane) : T p = σ • p := by
  set e0 : Plane := EuclideanSpace.single 0 1 with he0
  set e1 : Plane := EuclideanSpace.single 1 1 with he1
  have hT0 : T 0 = 0 := by
    have h := hlin 1 0 0
    simp only [one_smul, add_zero] at h
    simpa using h
  have hfe : flip e0 = e0 := by
    ext i; fin_cases i <;> simp [flip_apply_zero, flip_apply_one, he0]
  have hqe : quarter e0 = e1 := by
    ext i; fin_cases i <;> simp [quarter_zero, quarter_one, he0, he1]
  have h01 : T e0 1 = 0 := by
    have h := hf e0
    rw [hfe] at h
    have h1 := congrArg (fun v : Plane => v 1) h
    simp only [flip_apply_one] at h1
    linarith
  have h00 : T e0 0 = σ := by
    have h := hσ e0 (by rw [he0]; simp)
    rwa [he0, EuclideanSpace.inner_single_right, one_mul, conj_trivial, ← he0] at h
  have hTe0 : T e0 = σ • e0 := by
    ext i; fin_cases i
    · simpa [he0] using h00
    · simpa [he0] using h01
  have hTe1 : T e1 = σ • e1 := by
    rw [← hqe, hq, hTe0, map_smul]
  have hp : p = p 0 • e0 + (p 1 • e1 + 0) := by
    ext i; fin_cases i <;> simp [he0, he1]
  calc T p = T (p 0 • e0 + (p 1 • e1 + 0)) := by rw [← hp]
    _ = σ • (p 0 • e0 + (p 1 • e1 + 0)) := by
      rw [hlin, hlin, hT0, hTe0, hTe1]
      simp only [add_zero, smul_add, smul_comm σ]
    _ = σ • p := by rw [← hp]

end Symmetry

/-! ### The flux `G = 𝐚∇Φ - ξ𝐞` -/

lemma exists_square {K : Set Plane} (hK : IsCompact K) :
    ∃ l : ℝ, 0 < l ∧ K ⊆ openSquare 0 l := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨2 * |R| + 1, by positivity, fun x hx i => ?_⟩
  have h1 : ‖x‖ ≤ R := by simpa using hR hx
  have h2 : |x i| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x i
  have h3 := le_abs_self R
  rw [PiLp.zero_apply, sub_zero]
  linarith

/-- `𝐚∇Φ - ξ𝐞`. -/
noncomputable def meanFlux (η r : ℝ) (q : Plane) (b : Drift) (x : Plane) : Plane :=
  flux (density η b r) (stream η b r) (positionGrad η b r q) x -
    meanShift η b r q x • residual η b r x

lemma meanFlux_def (η r : ℝ) (q : Plane) (b : Drift) (x : Plane) :
    meanFlux η r q b x = flux (density η b r) (stream η b r) (positionGrad η b r q) x -
      meanShift η b r q x • residual η b r x := by
  rfl

lemma nice_meanFlux {η r : ℝ} {q : Plane} (h : Fields η r q) : Nice (meanFlux η r q) :=
  h.fluxNice.sub (h.shift.smul h.res)

lemma contDiff_residual {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) :
    ContDiff ℝ 1 (residual η b r) := by
  obtain ⟨C, h⟩ := Gauge.Residual.proof (η * r)
  exact (h η r b hη hr le_rfl (Drift.measurable_coe b) (Drift.norm_value_le b)).1

lemma localGauge {η r : ℝ} (hη : 0 < η) (hr : 0 < r) (b : Drift) {l : ℝ} (hl : 0 < l) :
    IsLocalGauge (openSquare 0 l) r (fun y => η • b y) (density η b r) (stream η b r)
      (residual η b r) :=
  Excess.LocalGauge.proof η r b hη hr 0 l hl

lemma divergence_residual {η r : ℝ} (hη : 0 < η) (hr : 0 < r) (b : Drift) (x : Plane) :
    divergence (residual η b r) x = (density η b r x - 1) * (r ^ 2)⁻¹ := by
  obtain ⟨l, hl, hs⟩ := exists_square (isCompact_singleton (x := x))
  have h := (localGauge hη hr b hl).divergence_eq x (hs rfl)
  have hr2 : r ^ 2 ≠ 0 := by positivity
  field_simp
  linear_combination h

lemma curl_residual {η r : ℝ} (hη : 0 < η) (hr : 0 < r) (b : Drift) (x : Plane) :
    curl (residual η b r) x = stream η b r x * (r ^ 2)⁻¹ := by
  obtain ⟨l, hl, hs⟩ := exists_square (isCompact_singleton (x := x))
  have h := (localGauge hη hr b hl).curl_eq x (hs rfl)
  have hr2 : r ^ 2 ≠ 0 := by positivity
  field_simp
  linear_combination h

/-- The continuity of the fields of one drift. -/
lemma continuous_fields (hreg : Excess.MeanShiftRegular.Stmt) {η r : ℝ} (hη : 0 < η)
    (hr : 0 < r) (b : Drift) (q : Plane) :
    ContDiff ℝ 1 (meanShift η b r q) ∧ Continuous (positionGrad η b r q) ∧
      Continuous (density η b r) ∧ Continuous (stream η b r) := by
  obtain ⟨⟨K, hK⟩, -⟩ := hreg η r hη hr
  have h1 := (hK b q).1
  obtain ⟨CD, -, hD⟩ := Gauge.Density.proof (η * r)
  obtain ⟨CR, hR⟩ := Gauge.Residual.proof (η * r)
  exact ⟨h1, continuous_const.add (Basic.continuous_gradient h1),
    (hD η r b hη.le hr le_rfl (Drift.measurable_coe b) (Drift.norm_value_le b)).1,
    (hR η r b hη.le hr le_rfl (Drift.measurable_coe b) (Drift.norm_value_le b)).2.2.1⟩

/-- `∫⟪𝐚∇Φ - ξ𝐞, ∇ψ⟫ = -∫ (ξ/r² + 𝐞·p) ψ` for `ψ ∈ C¹_c`, from (12.23). -/
lemma meanFlux_weak (hreg : Excess.MeanShiftRegular.Stmt) (hPhi : Excess.PhiEquation.Stmt)
    {η r : ℝ} (hη : 0 < η) (hr : 0 < r) (b : Drift) (q : Plane) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ x, ⟪meanFlux η r q b x, ∇ ψ x⟫ =
      -∫ x, (meanShift η b r q x * (r ^ 2)⁻¹ + ⟪residual η b r x, q⟫) * ψ x := by
  obtain ⟨hξ, hP, hρ, hk⟩ := continuous_fields hreg hη hr b q
  have he := (contDiff_residual hη.le hr b).continuous
  obtain ⟨l, hl, hs⟩ := exists_square hc.isCompact
  set U := openSquare 0 l with hU
  have hg : Continuous fun x => -(meanShift η b r q x • residual η b r x) :=
    (hξ.continuous.smul he).neg
  have hqq : Continuous fun x =>
      -(meanShift η b r q x / r ^ 2 + ⟪residual η b r x, q⟫) :=
    ((hξ.continuous.div_const _).add (he.inner continuous_const)).neg
  have hw := Bg.WeakSolH10.proof U (density η b r) (stream η b r) _ _ _
    (Spaces.isOpen_openSquare 0 l) (localGauge hη hr b hl).isCoeff
    (memLp_square_of_continuous hg _ _ _) (memLp_square_of_continuous hqq _ _ _)
    (memLp_square_of_continuous hP _ _ _) (hPhi η r b q hη hr 0 l hl) ψ (∇ ψ)
    (isH10_of_contDiff hψ hc hs)
  have hGc : Continuous (∇ ψ) := Basic.continuous_gradient hψ
  have h0 : ∀ x ∉ U, ∇ ψ x = 0 := by
    intro x hx
    have h : x ∉ tsupport ψ := fun h => hx (hs h)
    unfold gradient
    rw [fderiv_of_notMem_tsupport ℝ h, map_zero]
  have hGs : HasCompactSupport (∇ ψ) :=
    (hc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ Plane).symm) (map_zero _)
  have hflux : Continuous (flux (density η b r) (stream η b r) (positionGrad η b r q)) := by
    have hr' : Continuous fun x => rot (positionGrad η b r q x) := by
      simpa only [rotL_apply, Function.comp_def] using rotL.continuous.comp hP
    exact (hρ.smul hP).sub (hk.smul hr')
  have hint : ∀ V : Plane → Plane, Continuous V → Integrable (fun x => ⟪V x, ∇ ψ x⟫) :=
    fun V hV => (hV.inner hGc).integrable_of_hasCompactSupport
      (hGs.mono fun x hx h => hx (by simp only [h, inner_zero_right]))
  have hfull : ∀ V : Plane → Plane, ∫ x in U, ⟪V x, ∇ ψ x⟫ = ∫ x, ⟪V x, ∇ ψ x⟫ := fun V =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [h0 x hx, inner_zero_right]
  have hψ0 : ∀ x ∉ U, ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
  have hfull' : ∀ f : Plane → ℝ, ∫ x in U, f x * ψ x = ∫ x, f x * ψ x := fun f =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hψ0 x hx, mul_zero]
  have i1 := hint _ hg
  have i2 : Integrable (fun x => -(meanShift η b r q x / r ^ 2 + ⟪residual η b r x, q⟫) * ψ x) :=
    (hqq.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  rw [hfull] at hw
  rw [integral_sub i2.integrableOn i1.integrableOn, hfull', hfull] at hw
  have e : ∀ x, ⟪meanFlux η r q b x, ∇ ψ x⟫ =
      ⟪flux (density η b r) (stream η b r) (positionGrad η b r q) x, ∇ ψ x⟫ +
        ⟪-(meanShift η b r q x • residual η b r x), ∇ ψ x⟫ := by
    intro x
    rw [meanFlux_def, inner_sub_left, inner_neg_left, sub_eq_add_neg]
  simp only [e]
  rw [integral_add (hint _ hflux) i1, hw, sub_add_cancel, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  ring

/-! ### The means of the derivatives -/

lemma gradient_fields {ξ φ : Plane → ℝ} {x : Plane} (hξ : DifferentiableAt ℝ ξ x)
    (hφ : DifferentiableAt ℝ φ x) (v : Plane) :
    ⟪v, ∇ (ξ * φ) x⟫ = ξ x * ⟪v, ∇ φ x⟫ + φ x * ⟪v, ∇ ξ x⟫ := by
  simp only [real_inner_comm _ v, inner_gradient']
  rw [fderiv_mul hξ hφ]
  simp

section Identities

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {Q η r : ℝ}

/-- `⟨(𝐚∇Φ - ξ𝐞)·∇ξ⟩ = -⟨ξ²⟩/r² - ⟨ξ 𝐞·p⟩`. -/
lemma mean_flux_grad (hreg : Excess.MeanShiftRegular.Stmt) (hC : Model.Continuous.Stmt)
    (hPhi : Excess.PhiEquation.Stmt) (hQ : IsDriftLaw μ Q) (hη : 0 < η) (hr : 0 < r) (q : Plane) :
    stationaryMean μ (fun b x => ⟪meanFlux η r q b x, positionGrad η b r q x - q⟫ +
      meanShift η b r q x * (meanShift η b r q x * (r ^ 2)⁻¹ + ⟪residual η b r x, q⟫)) = 0 := by
  have h := fields hreg hC hη hr q
  have hD := h.grad.sub (Nice.const q)
  refine mean_divergence_eq_zero hQ (F := fun b x => meanShift η b r q x • meanFlux η r q b x)
    (h.shift.smul (nice_meanFlux h))
    (((nice_meanFlux h).inner hD).add (h.shift.mul
      ((h.shift.mul (Nice.const _)).add (h.res.inner (Nice.const q))))) fun b φ hφ => ?_
  obtain ⟨hξ, hP, hρ, hk⟩ := continuous_fields hreg hη hr b q
  have hξd := hξ.differentiable one_ne_zero
  have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by exact_mod_cast le_top)
  have hφd := hφ1.differentiable one_ne_zero
  have he := (contDiff_residual hη.le hr b).continuous
  have hw := meanFlux_weak hreg hPhi hη hr b q (ψ := meanShift η b r q * φ) (hξ.mul hφ1)
    (hφ.compact.mul_left)
  have hG : Continuous (meanFlux η r q b) := by
    have hr' : Continuous fun x => rot (positionGrad η b r q x) := by
      simpa only [rotL_apply, Function.comp_def] using rotL.continuous.comp hP
    exact ((hρ.smul hP).sub (hk.smul hr')).sub (hξ.continuous.smul he)
  have hDc : Continuous (∇ (meanShift η b r q)) := Basic.continuous_gradient hξ
  have hgrad : ∀ x, positionGrad η b r q x - q = ∇ (meanShift η b r q) x := fun x => by
    rw [positionGrad, add_sub_cancel_left]
  have i2 : Integrable (fun x => φ x * ⟪meanFlux η r q b x, ∇ (meanShift η b r q) x⟫) :=
    (hφ.continuous.mul (hG.inner hDc)).integrable_of_hasCompactSupport hφ.compact.mul_right
  have i1 : Integrable (fun x => ⟪meanShift η b r q x • meanFlux η r q b x, ∇ φ x⟫) :=
    ((hξ.continuous.smul hG).inner hφ.continuous_gradient).integrable_of_hasCompactSupport
      (hφ.hasCompactSupport_gradient.mono fun x hx h => hx (by
        simp only [h, inner_zero_right]))
  have i3 : Integrable (fun x => (meanShift η b r q x * (r ^ 2)⁻¹ + ⟪residual η b r x, q⟫) *
      (meanShift η b r q * φ) x) :=
    (((hξ.continuous.mul continuous_const).add (he.inner continuous_const)).mul
      (hξ.continuous.mul hφ.continuous)).integrable_of_hasCompactSupport
      (hφ.compact.mul_left.mul_left)
  have e : ∀ x, ⟪meanFlux η r q b x, ∇ (meanShift η b r q * φ) x⟫ =
      ⟪meanShift η b r q x • meanFlux η r q b x, ∇ φ x⟫ +
        φ x * ⟪meanFlux η r q b x, ∇ (meanShift η b r q) x⟫ := by
    intro x
    rw [gradient_fields (hξd x) (hφd x), real_inner_smul_left]
  simp only [e] at hw
  rw [integral_add i1 i2] at hw
  have e2 : ∀ x, (⟪meanFlux η r q b x, positionGrad η b r q x - q⟫ +
      meanShift η b r q x * (meanShift η b r q x * (r ^ 2)⁻¹ + ⟪residual η b r x, q⟫)) * φ x =
      φ x * ⟪meanFlux η r q b x, ∇ (meanShift η b r q) x⟫ +
        (meanShift η b r q x * (r ^ 2)⁻¹ + ⟪residual η b r x, q⟫) *
          (meanShift η b r q * φ) x := by
    intro x
    rw [hgrad, Pi.mul_apply]
    ring
  simp only [e2]
  rw [integral_add i2 i3]
  linarith

/-- `⟨ξ 𝐞·∇ξ⟩ = -⟨ξ²(ρ-1)⟩/(2r²)`. -/
lemma mean_residual_grad (hreg : Excess.MeanShiftRegular.Stmt) (hC : Model.Continuous.Stmt)
    (hQ : IsDriftLaw μ Q) (hη : 0 < η) (hr : 0 < r) (q : Plane) :
    stationaryMean μ (fun b x =>
      meanShift η b r q x * ⟪residual η b r x, positionGrad η b r q x - q⟫ +
      meanShift η b r q x * meanShift η b r q x * 2⁻¹ *
        ((density η b r x - 1) * (r ^ 2)⁻¹)) = 0 := by
  have h := fields hreg hC hη hr q
  have hD := h.grad.sub (Nice.const q)
  have h2 := (h.shift.mul h.shift).mul (Nice.const (2⁻¹ : ℝ))
  refine mean_divergence_eq_zero hQ
    (F := fun b x => (meanShift η b r q x * meanShift η b r q x * 2⁻¹) • residual η b r x)
    (h2.smul h.res) ((h.shift.mul (h.res.inner hD)).add
      (h2.mul ((h.rho.sub (Nice.const 1)).mul (Nice.const _)))) fun b φ hφ => ?_
  obtain ⟨hξ, hP, hρ, hk⟩ := continuous_fields hreg hη hr b q
  have hξd := hξ.differentiable one_ne_zero
  have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by exact_mod_cast le_top)
  have hφd := hφ1.differentiable one_ne_zero
  have he1 := contDiff_residual hη.le hr b
  have he := he1.continuous
  set w : Plane → ℝ := fun x => meanShift η b r q x * meanShift η b r q x * 2⁻¹ with hwd
  have hw1 : ContDiff ℝ 1 w := (hξ.mul hξ).mul contDiff_const
  have hDc : Continuous (∇ (meanShift η b r q)) := Basic.continuous_gradient hξ
  have hgrad : ∀ x, positionGrad η b r q x - q = ∇ (meanShift η b r q) x := fun x => by
    rw [positionGrad, add_sub_cancel_left]
  have htest := integral_residual_test he1 (ψ := w * φ) (hw1.mul hφ1) (hφ.compact.mul_left)
  have hwg : ∀ x (v : Plane), ⟪v, ∇ w x⟫ =
      meanShift η b r q x * ⟪v, ∇ (meanShift η b r q) x⟫ := by
    intro x v
    have e : w = (meanShift η b r q * meanShift η b r q) * fun _ => (2⁻¹ : ℝ) := rfl
    rw [e, gradient_fields ((hξd x).mul (hξd x)) (differentiableAt_const _),
      gradient_fields (hξd x) (hξd x)]
    have : ∇ (fun _ : Plane => (2⁻¹ : ℝ)) x = 0 := by
      unfold gradient
      simp
    rw [this, inner_zero_right, Pi.mul_apply]
    ring
  have e : ∀ x, ⟪residual η b r x, ∇ (w * φ) x⟫ = ⟪w x • residual η b r x, ∇ φ x⟫ +
      φ x * (meanShift η b r q x * ⟪residual η b r x, ∇ (meanShift η b r q) x⟫) := by
    intro x
    rw [gradient_fields (hw1.differentiable one_ne_zero x) (hφd x), real_inner_smul_left, hwg]
  have i1 : Integrable (fun x => ⟪w x • residual η b r x, ∇ φ x⟫) :=
    ((hw1.continuous.smul he).inner hφ.continuous_gradient).integrable_of_hasCompactSupport
      (hφ.hasCompactSupport_gradient.mono fun x hx h => hx (by
        simp only [h, inner_zero_right]))
  have i2 : Integrable (fun x => φ x *
      (meanShift η b r q x * ⟪residual η b r x, ∇ (meanShift η b r q) x⟫)) :=
    (hφ.continuous.mul (hξ.continuous.mul (he.inner hDc))).integrable_of_hasCompactSupport
      hφ.compact.mul_right
  have i3 : Integrable (fun x => divergence (residual η b r) x * (w * φ) x) := by
    have hdc : Continuous (divergence (residual η b r)) := by
      simp only [funext (divergence_residual hη hr b)]
      exact (hρ.sub continuous_const).mul continuous_const
    exact (hdc.mul (hw1.continuous.mul hφ.continuous)).integrable_of_hasCompactSupport
      (hφ.compact.mul_left.mul_left)
  simp only [e] at htest
  rw [integral_add i1 i2] at htest
  have e2 : ∀ x, (meanShift η b r q x * ⟪residual η b r x, positionGrad η b r q x - q⟫ +
      meanShift η b r q x * meanShift η b r q x * 2⁻¹ * ((density η b r x - 1) * (r ^ 2)⁻¹)) *
        φ x =
      φ x * (meanShift η b r q x * ⟪residual η b r x, ∇ (meanShift η b r q) x⟫) +
        divergence (residual η b r) x * (w * φ) x := by
    intro x
    rw [hgrad, divergence_residual hη hr, Pi.mul_apply, hwd]
    ring
  change ∫ x, ⟪w x • residual η b r x, ∇ φ x⟫ = _
  simp only [e2]
  rw [integral_add i2 i3]
  linarith

/-- `⟨∇ξ⟩ = 0`. -/
lemma mean_grad (hreg : Excess.MeanShiftRegular.Stmt) (hC : Model.Continuous.Stmt)
    (hQ : IsDriftLaw μ Q) (hη : 0 < η) (hr : 0 < r) (q : Plane) :
    stationaryMean μ (fun b x => positionGrad η b r q x - q) = 0 := by
  have h := fields hreg hC hη hr q
  have hD := h.grad.sub (Nice.const q)
  rw [← inner_self_eq_zero (𝕜 := ℝ), ← hD.mean_inner]
  set v := stationaryMean μ (fun b x => positionGrad η b r q x - q) with hv
  refine mean_divergence_eq_zero hQ (F := fun b x => meanShift η b r q x • v)
    (h.shift.smul (Nice.const v)) (hD.inner (Nice.const v)) fun b φ hφ => ?_
  obtain ⟨hξ, -⟩ := continuous_fields hreg hη hr b q
  have hξd := hξ.differentiable one_ne_zero
  have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by exact_mod_cast le_top)
  have hφd := hφ1.differentiable one_ne_zero
  have hDc : Continuous (∇ (meanShift η b r q)) := Basic.continuous_gradient hξ
  have hgrad : ∀ x, positionGrad η b r q x - q = ∇ (meanShift η b r q) x := fun x => by
    rw [positionGrad, add_sub_cancel_left]
  have h0 : ∫ x, fderiv ℝ (meanShift η b r q * φ) x v = 0 :=
    integral_fderiv_c1 (hξ.mul hφ1) (hφ.compact.mul_left (f := meanShift η b r q)) v
  have e : ∀ x, fderiv ℝ (meanShift η b r q * φ) x v =
      ⟪meanShift η b r q x • v, ∇ φ x⟫ + ⟪∇ (meanShift η b r q) x, v⟫ * φ x := by
    intro x
    rw [← inner_gradient', real_inner_comm, gradient_fields (hξd x) (hφd x),
      real_inner_smul_left, real_inner_comm v (∇ (meanShift η b r q) x)]
    ring
  have i1 : Integrable (fun x => ⟪meanShift η b r q x • v, ∇ φ x⟫) :=
    ((hξ.continuous.smul continuous_const).inner
      hφ.continuous_gradient).integrable_of_hasCompactSupport
      (hφ.hasCompactSupport_gradient.mono fun x hx h => hx (by
        simp only [h, inner_zero_right]))
  have i2 : Integrable (fun x => ⟪∇ (meanShift η b r q) x, v⟫ * φ x) :=
    ((hDc.inner continuous_const).mul hφ.continuous).integrable_of_hasCompactSupport
      hφ.compact.mul_left
  simp only [e] at h0
  rw [integral_add i1 i2] at h0
  have e1 : (fun x => ⟪positionGrad η b r q x - q, v⟫ * φ x) =
      fun x => ⟪∇ (meanShift η b r q) x, v⟫ * φ x := funext fun x => by rw [hgrad]
  change ∫ x, ⟪meanShift η b r q x • v, ∇ φ x⟫ =
    -∫ x, ⟪positionGrad η b r q x - q, v⟫ * φ x
  rw [e1]
  linarith

/-- `⟨ρ-1⟩ = 0`. -/
lemma mean_density (hreg : Excess.MeanShiftRegular.Stmt) (hC : Model.Continuous.Stmt)
    (hQ : IsDriftLaw μ Q) (hη : 0 < η) (hr : 0 < r) :
    stationaryMean μ (fun b x => density η b r x - 1) = 0 := by
  have h := fields hreg hC hη hr 0
  have h1 := (h.rho.sub (Nice.const 1)).mul (Nice.const (r ^ 2)⁻¹)
  have h2 : stationaryMean μ (fun b x => (density η b r x - 1) * (r ^ 2)⁻¹) = 0 := by
    refine mean_divergence_eq_zero hQ (F := fun b => residual η b r) h.res h1 fun b φ hφ => ?_
    have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by exact_mod_cast le_top)
    rw [integral_residual_test (contDiff_residual hη.le hr b) hφ1 hφ.compact]
    simp only [divergence_residual hη hr]
  have hr2 : (r ^ 2)⁻¹ ≠ 0 := by positivity
  simp only [stationaryMean, integral_mul_const] at h2 ⊢
  exact (mul_eq_zero.1 h2).resolve_right hr2

/-- `⟨k⟩ = 0`. -/
lemma mean_stream (hreg : Excess.MeanShiftRegular.Stmt) (hC : Model.Continuous.Stmt)
    (hQ : IsDriftLaw μ Q) (hη : 0 < η) (hr : 0 < r) :
    stationaryMean μ (fun b => stream η b r) = 0 := by
  have h := fields hreg hC hη hr 0
  have h1 := h.stream.mul (Nice.const (-(r ^ 2)⁻¹))
  have h2 : stationaryMean μ (fun b x => stream η b r x * -(r ^ 2)⁻¹) = 0 := by
    refine mean_divergence_eq_zero hQ (F := fun b x => rot (residual η b r x)) h.res.rot h1
      fun b φ hφ => ?_
    have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by exact_mod_cast le_top)
    rw [integral_rot_residual_test (contDiff_residual hη.le hr b) hφ1 hφ.compact, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [curl_residual hη hr]
    ring
  have hr2 : -(r ^ 2)⁻¹ ≠ 0 := neg_ne_zero.2 (by positivity)
  simp only [stationaryMean, integral_mul_const] at h2 ⊢
  exact (mul_eq_zero.1 h2).resolve_right hr2

/-- `p·⟨𝐚∇Φ - ξ𝐞⟩ = σ` for `|p| = 1`. -/
lemma mean_flux_unit (hreg : Excess.MeanShiftRegular.Stmt) (hC : Model.Continuous.Stmt)
    (hPhi : Excess.PhiEquation.Stmt) (hEn : Excess.MeanEnergy.Stmt) (hQ : IsDriftLaw μ Q)
    (hη : 0 < η) (hr : 0 < r) (q : Plane) (hq : ‖q‖ = 1) :
    ⟪stationaryMean μ (meanFlux η r q), q⟫ = runningDiffusivity μ η r := by
  have h := fields hreg hC hη hr q
  have hD := h.grad.sub (Nice.const q)
  have h1 := mean_flux_grad hreg hC hPhi hQ hη hr q
  have h2 := mean_residual_grad hreg hC hQ hη hr q
  have h3 := hEn μ Q hQ η r hη hr q hq
  set g1 : Drift → Plane → ℝ := fun b x => ⟪meanFlux η r q b x, positionGrad η b r q x - q⟫ +
    meanShift η b r q x * (meanShift η b r q x * (r ^ 2)⁻¹ + ⟪residual η b r x, q⟫) with hg1
  set g2 : Drift → Plane → ℝ := fun b x =>
    meanShift η b r q x * ⟪residual η b r x, positionGrad η b r q x - q⟫ +
      meanShift η b r q x * meanShift η b r q x * 2⁻¹ * ((density η b r x - 1) * (r ^ 2)⁻¹)
    with hg2
  set E : Drift → Plane → ℝ := fun b x => density η b r x * ‖positionGrad η b r q x‖ ^ 2 with hE
  set A : Drift → Plane → ℝ := fun b x => (meanShift η b r q x / r) ^ 2 with hA
  set B : Drift → Plane → ℝ := fun b x =>
    density η b r x * (meanShift η b r q x / r) ^ 2 with hB
  have nA : Nice A := by
    have e : A = fun (b : Drift) x =>
        (meanShift η b r q x * r⁻¹) * (meanShift η b r q x * r⁻¹) := by
      funext b x; simp only [hA]; ring
    rw [e]
    exact (h.shift.mul (Nice.const _)).mul (h.shift.mul (Nice.const _))
  have nB : Nice B := h.rho.mul nA
  have nE : Nice E := by
    have e : E = fun (b : Drift) x => density η b r x *
        ⟪positionGrad η b r q x, positionGrad η b r q x⟫ := by
      funext b x; simp only [hE, real_inner_self_eq_norm_sq]
    rw [e]
    exact h.rho.mul (h.grad.inner h.grad)
  have ng1 : Nice g1 := ((nice_meanFlux h).inner hD).add (h.shift.mul
    ((h.shift.mul (Nice.const _)).add (h.res.inner (Nice.const q))))
  have ng2 : Nice g2 := (h.shift.mul (h.res.inner hD)).add
    (((h.shift.mul h.shift).mul (Nice.const (2⁻¹ : ℝ))).mul
      ((h.rho.sub (Nice.const 1)).mul (Nice.const _)))
  have e : (fun b x => ⟪meanFlux η r q b x, q⟫) =
      fun b x => E b x + (A b x + B b x) * 2⁻¹ - g1 b x - g2 b x := by
    funext b x
    have hflux : ⟪meanFlux η r q b x, positionGrad η b r q x⟫ =
        density η b r x * ‖positionGrad η b r q x‖ ^ 2 -
          meanShift η b r q x * ⟪residual η b r x, positionGrad η b r q x⟫ := by
      have h0 : ⟪rot (positionGrad η b r q x), positionGrad η b r q x⟫ = 0 := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, rot,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [meanFlux_def, inner_sub_left, real_inner_smul_left, flux, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, h0, mul_zero, sub_zero,
        real_inner_self_eq_norm_sq]
    simp only [hg1, hg2, hE, hA, hB, inner_sub_right, hflux]
    ring
  have nAB := (nA.add nB).mul (Nice.const (2⁻¹ : ℝ))
  have hsum : stationaryMean μ (fun b x => (A b x + B b x) * 2⁻¹) =
      (stationaryMean μ A + stationaryMean μ B) / 2 := by
    rw [← nA.mean_add nB, div_eq_mul_inv]
    simp only [stationaryMean, integral_mul_const]
  rw [← (nice_meanFlux h).mean_inner, e, ((nE.add nAB).sub ng1).mean_sub ng2,
    (nE.add nAB).mean_sub ng1, nE.mean_add nAB, hsum, h1, h2, h3]
  ring

/-! ### Linearity and symmetry of the flux -/

lemma positionGrad_lin (hreg : Excess.MeanShiftRegular.Stmt) (hη : 0 < η) (hr : 0 < r)
    (b : Drift) (c : ℝ) (p q x : Plane) :
    positionGrad η b r (c • p + q) x = c • positionGrad η b r p x + positionGrad η b r q x := by
  have hd := fun v => (continuous_fields hreg hη hr b v).1.differentiable one_ne_zero x
  have e : meanShift η b r (c • p + q) =
      fun y => c * meanShift η b r p y + meanShift η b r q y :=
    funext fun y => (hreg η r hη hr).2.1 b p q y c
  have h : ∇ (meanShift η b r (c • p + q)) x =
      c • ∇ (meanShift η b r p) x + ∇ (meanShift η b r q) x := by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_add_left, real_inner_smul_left, inner_gradient', inner_gradient',
      inner_gradient', e, fderiv_fun_add ((hd p).const_mul c) (hd q), fderiv_const_mul (hd p)]
    simp
  simp only [positionGrad, h, smul_add]
  abel

lemma meanFlux_lin (hreg : Excess.MeanShiftRegular.Stmt) (hη : 0 < η) (hr : 0 < r)
    (b : Drift) (c : ℝ) (p q x : Plane) :
    meanFlux η r (c • p + q) b x = c • meanFlux η r p b x + meanFlux η r q b x := by
  have h1 := (hreg η r hη hr).2.1 b p q x c
  simp only [meanFlux_def, flux, positionGrad_lin hreg hη hr, h1, ← rotL_apply, map_add,
    map_smul]
  module

lemma meanFlux_conj (hreg : Excess.MeanShiftRegular.Stmt) (hη : 0 < η) (hr : 0 < r)
    (O : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ) (hO : ∀ v, rot (O v) = s • O (rot v))
    (b : Drift) (q x : Plane) :
    meanFlux η r q (Drift.conj O b) x = O.symm (meanFlux η r (O q) b (O x)) := by
  obtain ⟨h1, h2, h3⟩ := gauge_conj Gauge.Affine.proof hη.le hr b O hO x
  have hrot : ∀ w, s • rot (O.symm w) = O.symm (rot w) := by
    intro w
    have h := hO (O.symm w)
    rw [O.apply_symm_apply] at h
    rw [h, map_smul, O.symm_apply_apply]
  have hP := positionGrad_conj Resolvent.Affine.proof hreg hη hr b O q x
  have hξ := meanShift_conj Resolvent.Affine.proof hr b O q x (η := η)
  have hk : (s * stream η b r (O x)) • rot (O.symm (positionGrad η b r (O q) (O x))) =
      stream η b r (O x) • O.symm (rot (positionGrad η b r (O q) (O x))) := by
    rw [mul_comm, mul_smul, hrot]
  simp only [meanFlux_def, flux, h1, h2, h3, hP, hξ, hk, map_sub, map_smul]

lemma mean_meanFlux_iso (hreg : Excess.MeanShiftRegular.Stmt) (hC : Model.Continuous.Stmt)
    (hQ : IsDriftLaw μ Q) (hη : 0 < η) (hr : 0 < r) (O : Plane ≃ₗᵢ[ℝ] Plane)
    (hsq : O '' openSquare 0 2 = openSquare 0 2) (s : ℝ)
    (hO : ∀ v, rot (O v) = s • O (rot v)) (k : Fin 2 → ℤ)
    (hcell : MeasurePreserving (fun x => O x + latticePoint k) cellMeasure cellMeasure)
    (q : Plane) :
    stationaryMean μ (meanFlux η r (O q)) = O (stationaryMean μ (meanFlux η r q)) := by
  have h := nice_meanFlux (fields hreg hC hη hr q)
  have h' := nice_meanFlux (fields hreg hC hη hr (O q))
  have e : (fun (b : Drift) x => meanFlux η r q (Drift.conj O b) x) =
      fun b x => (O.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane)
        (meanFlux η r (O q) b (O x)) :=
    funext fun b => funext fun x => meanFlux_conj hreg hη hr O s hO b q x
  have h1 := mean_conj hQ h O hsq
  rw [e, mean_clm (integrable_rotate h' O), mean_rotate hQ h' O k hcell] at h1
  rw [← h1]
  exact (O.apply_symm_apply _).symm

end Identities

end ExcMean

open ExcMean

theorem Excess.MeanFlux.proof : Excess.MeanFlux.Stmt := by
  have hreg : Excess.MeanShiftRegular.Stmt :=
    Excess.MeanShiftRegular.proof
  have hC : Model.Continuous.Stmt :=
    continuous_fields_drift
  have hPhi : Excess.PhiEquation.Stmt :=
    Excess.PhiEquation.proof
  have hEn : Excess.MeanEnergy.Stmt :=
    Excess.MeanEnergy.proof
  intro μ _ Q hQ η r hη hr p
  have hN := fun q : Plane => nice_meanFlux (fields hreg hC hη hr q)
  set T : Plane → Plane := fun q => stationaryMean μ (meanFlux η r q) with hT
  have hlin : ∀ (c : ℝ) (p q : Plane), T (c • p + q) = c • T p + T q := by
    intro c p q
    have e : meanFlux η r (c • p + q) =
        fun b x => c • meanFlux η r p b x + meanFlux η r q b x :=
      funext fun b => funext fun x => meanFlux_lin hreg hη hr b c p q x
    have hc : Nice fun b x => c • meanFlux η r p b x := (Nice.const c).smul (hN p)
    simp only [hT]
    rw [e, hc.mean_add (hN q), mean_smul]
  have hquarter : ∀ p, T (quarter p) = quarter (T p) := fun p =>
    mean_meanFlux_iso hreg hC hQ hη hr quarter quarter_square 1 rot_quarter
      ![1, 0] quarter_cell p
  have hflip : ∀ p, T (flip p) = flip (T p) := fun p =>
    mean_meanFlux_iso hreg hC hQ hη hr flip flip_square (-1) rot_flip
      ![0, 1] flip_cell p
  have hTp := eq_smul_of_symmetric hlin hquarter hflip
    (fun q hq => mean_flux_unit hreg hC hPhi hEn hQ hη hr q hq) p
  have h := fields hreg hC hη hr p
  refine ⟨?_, ?_, mean_density hreg hC hQ hη hr, mean_stream hreg hC hQ hη hr⟩
  · have e : (fun b : Drift => flux (density η b r) (stream η b r) (positionGrad η b r p)) =
        fun (b : Drift) x => meanFlux η r p b x + meanShift η b r p x • residual η b r x :=
      funext fun b => funext fun x => by rw [meanFlux_def, sub_add_cancel]
    rw [e, (hN p).mean_add (h.shift.smul h.res)]
    exact congrArg (· + _) hTp
  · have h1 := mean_grad hreg hC hQ hη hr p
    rw [h.grad.mean_sub (Nice.const p), mean_const, sub_eq_zero] at h1
    exact h1

end PlanarDrift
