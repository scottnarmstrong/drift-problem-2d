module

public import PlanarDrift.Proofs.Excess.Mean.Symmetry

/-! Stationary bounded fields: `ξ`, `∇Φ` and the fields of the gauge are of this kind (used without
a word in §12.4). -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ExcMean

/-- A field of the drift and the point which is measurable, bounded and covariant under the
translations of `ℤ²`. -/
structure Nice {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (F : Drift → Plane → E) : Prop where
  meas : Measurable (Function.uncurry F)
  bdd : ∃ C : ℝ, ∀ b x, ‖F b x‖ ≤ C
  stat : ∀ (k : Fin 2 → ℤ) (b : Drift) (x : Plane),
    F (Drift.shift (latticePoint k) b) x = F b (x + latticePoint k)

namespace Nice

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {F G : Drift → Plane → E} {f g : Drift → Plane → ℝ}

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
lemma const (c : E) : Nice fun _ _ => c :=
  ⟨measurable_const, ⟨‖c‖, fun _ _ => le_rfl⟩, fun _ _ _ => rfl⟩

omit [NormedSpace ℝ E] in
lemma add (hF : Nice F) (hG : Nice G) : Nice fun b x => F b x + G b x := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨D, hD⟩ := hG.bdd
  refine ⟨hF.meas.add hG.meas, ⟨C + D, fun b x => ?_⟩, fun k b x => ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add (hC b x) (hD b x))
  · simp only [hF.stat, hG.stat]

omit [NormedSpace ℝ E] in
lemma sub (hF : Nice F) (hG : Nice G) : Nice fun b x => F b x - G b x := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨D, hD⟩ := hG.bdd
  refine ⟨hF.meas.sub hG.meas, ⟨C + D, fun b x => ?_⟩, fun k b x => ?_⟩
  · exact (norm_sub_le _ _).trans (add_le_add (hC b x) (hD b x))
  · simp only [hF.stat, hG.stat]

lemma smul (hf : Nice f) (hF : Nice F) : Nice fun b x => f b x • F b x := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨D, hD⟩ := hf.bdd
  refine ⟨hf.meas.smul hF.meas, ⟨D * C, fun b x => ?_⟩, fun k b x => ?_⟩
  · rw [norm_smul]
    exact mul_le_mul (hD b x) (hC b x) (norm_nonneg _) ((norm_nonneg _).trans (hD b x))
  · simp only [hf.stat, hF.stat]

lemma mul (hf : Nice f) (hg : Nice g) : Nice fun b x => f b x * g b x :=
  hf.smul hg

end General

lemma inner {F G : Drift → Plane → Plane} (hF : Nice F) (hG : Nice G) :
    Nice fun b x => ⟪F b x, G b x⟫ := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨D, hD⟩ := hG.bdd
  refine ⟨Measurable.inner (𝕜 := ℝ) hF.meas hG.meas, ⟨C * D, fun b x => ?_⟩, fun k b x => ?_⟩
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hC b x) (hD b x) (norm_nonneg _) ((norm_nonneg _).trans (hC b x)))
  · simp only [hF.stat, hG.stat]

lemma clm {F : Drift → Plane → Plane} (hF : Nice F) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (L : Plane →L[ℝ] E) :
    Nice fun b x => L (F b x) := by
  obtain ⟨C, hC⟩ := hF.bdd
  refine ⟨L.continuous.measurable.comp hF.meas, ⟨‖L‖ * C, fun b x => ?_⟩, fun k b x => ?_⟩
  · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC b x) (norm_nonneg _))
  · simp only [hF.stat]

end Nice

/-- `J` as a continuous linear map. -/
noncomputable def rotL : Plane →L[ℝ] Plane := (quarter.toContinuousLinearEquiv : Plane →L[ℝ] Plane)

lemma rotL_apply (v : Plane) : rotL v = rot v := by
  rw [← quarter_apply]
  rfl

lemma Nice.rot {F : Drift → Plane → Plane} (hF : Nice F) : Nice fun b x => rot (F b x) := by
  simpa only [rotL_apply] using hF.clm rotL

/-- The fields `ξ`, `∇Φ`, `ρ`, `𝐞`, `k` at one length. -/
structure Fields (η r : ℝ) (p : Plane) : Prop where
  shift : Nice fun b x => meanShift η b r p x
  grad : Nice fun b x => positionGrad η b r p x
  rho : Nice fun b x => density η b r x
  res : Nice fun b x => residual η b r x
  stream : Nice fun b x => stream η b r x

lemma fields (hreg : Excess.MeanShiftRegular.Stmt) (hC : Model.Continuous.Stmt) {η r : ℝ}
    (hη : 0 < η) (hr : 0 < r) (p : Plane) : Fields η r p := by
  obtain ⟨⟨K, hK⟩, -, hmeas, hshift⟩ := hreg η r hη hr
  obtain ⟨Kg, hKg1, hKg⟩ := gauge_bounds Gauge.Density.proof Gauge.Residual.proof hη.le hr
  obtain ⟨hρm, hem, hkm⟩ := gauge_measurable hC hη.le hr
  have hg := fun (k : Fin 2 → ℤ) (b : Drift) (x : Plane) =>
    gauge_shift Gauge.Affine.proof hη.le hr b (latticePoint k) x
  refine ⟨⟨(hmeas p).1, ⟨K * ‖p‖, fun b x => ?_⟩, fun k b x => hshift b p _ x⟩,
    ⟨(hmeas p).2, ⟨K * ‖p‖, fun b x => ((hK b p).2 x).2⟩, fun k b x => ?_⟩,
    ⟨hρm, ⟨Kg, fun b x => ?_⟩, fun k b x => (hg k b x).1⟩,
    ⟨hem, ⟨Kg, fun b x => (hKg b x).2.2.1⟩, fun k b x => (hg k b x).2.1⟩,
    ⟨hkm, ⟨Kg, fun b x => (hKg b x).2.2.2⟩, fun k b x => (hg k b x).2.2⟩⟩
  · rw [Real.norm_eq_abs]
    exact ((hK b p).2 x).1
  · exact positionGrad_shift hreg hη hr b p _ x
  · rw [Real.norm_of_nonneg (GaugeLemmas.density_nonneg _ _ _ _)]
    exact (hKg b x).2.1

/-! ### Means of nice fields -/

section Means

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {F G : Drift → Plane → E} {μ : Measure Drift}
  [IsProbabilityMeasure μ]

omit [NormedSpace ℝ E] in
lemma Nice.integrable (hF : Nice F) (ν : Measure Plane) [IsFiniteMeasure ν] :
    Integrable (Function.uncurry F) (μ.prod ν) := by
  obtain ⟨C, hC⟩ := hF.bdd
  exact integrable_prod_of_bound hF.meas.stronglyMeasurable C hC ν

lemma Nice.mean_eq (hF : Nice F) :
    stationaryMean μ F = ∫ a, F a.1 a.2 ∂(μ.prod cellMeasure) :=
  stationaryMean_eq_prod (hF.integrable cellMeasure)

lemma Nice.mean_add (hF : Nice F) (hG : Nice G) :
    stationaryMean μ (fun b x => F b x + G b x) = stationaryMean μ F + stationaryMean μ G := by
  have h1 : Integrable (fun a : Drift × Plane => F a.1 a.2) (μ.prod cellMeasure) :=
    hF.integrable cellMeasure
  have h2 : Integrable (fun a : Drift × Plane => G a.1 a.2) (μ.prod cellMeasure) :=
    hG.integrable cellMeasure
  rw [(hF.add hG).mean_eq, hF.mean_eq, hG.mean_eq, integral_add h1 h2]

lemma Nice.mean_sub (hF : Nice F) (hG : Nice G) :
    stationaryMean μ (fun b x => F b x - G b x) = stationaryMean μ F - stationaryMean μ G := by
  have h1 : Integrable (fun a : Drift × Plane => F a.1 a.2) (μ.prod cellMeasure) :=
    hF.integrable cellMeasure
  have h2 : Integrable (fun a : Drift × Plane => G a.1 a.2) (μ.prod cellMeasure) :=
    hG.integrable cellMeasure
  rw [(hF.sub hG).mean_eq, hF.mean_eq, hG.mean_eq, integral_sub h1 h2]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure μ] in
lemma mean_smul (c : ℝ) : stationaryMean μ (fun b x => c • F b x) = c • stationaryMean μ F := by
  simp only [stationaryMean, integral_smul]

end Means

lemma Nice.mean_inner {F : Drift → Plane → Plane} (hF : Nice F) {μ : Measure Drift}
    [IsProbabilityMeasure μ] (v : Plane) :
    stationaryMean μ (fun b x => ⟪F b x, v⟫) = ⟪stationaryMean μ F, v⟫ := by
  have hi : Integrable (fun a : Drift × Plane => F a.1 a.2) (μ.prod cellMeasure) :=
    hF.integrable cellMeasure
  rw [(hF.inner (Nice.const v)).mean_eq, hF.mean_eq, real_inner_comm,
    ← integral_inner (𝕜 := ℝ) hi v]
  simp only [real_inner_comm]

end ExcMean

end PlanarDrift
