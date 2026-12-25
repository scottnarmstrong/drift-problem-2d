module

public import PlanarDrift.Statements.Bg.ProbMean
public import PlanarDrift.Proofs.Model.Covariance.CovInt

/-! Covariances of integrals, and the exchange of the two marginals of a field `𝐝(x,y)` whose law is
invariant under `ℤ²`, (5.7), §5.2 (Lemma 3.2). This is the part of the proof of
Lemma 3.2 which does not use anything about the drift. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

section general

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure α} {κ : Measure β} [SFinite ν] [SFinite κ]

private theorem integrable_of_bound {X : Ω → α → ℝ} (hX : Measurable (Function.uncurry X))
    {A : ℝ≥0∞} (hA : A ≠ ∞) (h1 : ∀ ω, ∫⁻ a, ‖X ω a‖ₑ ∂ν ≤ A) :
    Integrable (Function.uncurry X) (μ.prod ν) := by
  refine ⟨hX.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hX.enorm.aemeasurable]
  calc ∫⁻ ω, ∫⁻ a, ‖X ω a‖ₑ ∂ν ∂μ ≤ ∫⁻ _, A ∂μ := lintegral_mono h1
    _ = A := by rw [lintegral_const, measure_univ, mul_one]
    _ < ∞ := hA.lt_top

/-- The covariance of two integrals is the integral of the covariances, if the integrals converge
absolutely, uniformly in the realization. -/
theorem cov_integral {X : Ω → α → ℝ} {Y : Ω → β → ℝ} (hX : Measurable (Function.uncurry X))
    (hY : Measurable (Function.uncurry Y)) {A : ℝ≥0∞} (hA : A ≠ ∞)
    (h1 : ∀ ω, ∫⁻ a, ‖X ω a‖ₑ ∂ν ≤ A) (h2 : ∀ ω, ∫⁻ b, ‖Y ω b‖ₑ ∂κ ≤ A) :
    cov[fun ω => ∫ a, X ω a ∂ν, fun ω => ∫ b, Y ω b ∂κ; μ] =
      ∫ q, cov[fun ω => X ω q.1, fun ω => Y ω q.2; μ] ∂(ν.prod κ) := by
  have iX := integrable_of_bound (μ := μ) hX hA h1
  have iY := integrable_of_bound (μ := μ) hY hA h2
  have mXY : Measurable fun p : Ω × α × β => X p.1 p.2.1 * Y p.1 p.2.2 :=
    (hX.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hY.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have iXY : Integrable (fun p : Ω × α × β => X p.1 p.2.1 * Y p.1 p.2.2)
      (μ.prod (ν.prod κ)) := by
    refine integrable_of_bound (X := fun ω (q : α × β) => X ω q.1 * Y ω q.2) mXY
      (A := A * A) (ENNReal.mul_ne_top hA hA) fun ω => ?_
    simp only [enorm_mul]
    rw [lintegral_prod_mul (hX.of_uncurry_left.enorm.aemeasurable)
      (hY.of_uncurry_left.enorm.aemeasurable)]
    exact mul_le_mul' (h1 ω) (h2 ω)
  have hae : ∀ᵐ q ∂(ν.prod κ), cov[fun ω => X ω q.1, fun ω => Y ω q.2; μ] =
      ∫ ω, X ω q.1 * Y ω q.2 ∂μ - (∫ ω, X ω q.1 ∂μ) * ∫ ω, Y ω q.2 ∂μ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae iX.prod_left_ae,
      Measure.quasiMeasurePreserving_snd.ae iY.prod_left_ae, iXY.prod_left_ae] with q h h' h''
    exact CovFields.cov_eq_sub h h' h''
  have j₁ : Integrable (fun q : α × β => ∫ ω, X ω q.1 * Y ω q.2 ∂μ) (ν.prod κ) :=
    iXY.integral_prod_right
  have j₂ : Integrable (fun q : α × β => (∫ ω, X ω q.1 ∂μ) * ∫ ω, Y ω q.2 ∂μ) (ν.prod κ) :=
    iX.integral_prod_right.mul_prod iY.integral_prod_right
  rw [integral_congr_ae hae, integral_sub j₁ j₂]
  have l₁ : Integrable (fun ω => ∫ a, X ω a ∂ν) μ := iX.integral_prod_left
  have l₂ : Integrable (fun ω => ∫ b, Y ω b ∂κ) μ := iY.integral_prod_left
  rw [CovFields.cov_eq_sub l₁ l₂]
  · congr 1
    · simp only [← integral_prod_mul]
      exact integral_integral_swap iXY
    · exact (congrArg₂ (· * ·) (integral_integral_swap iX) (integral_integral_swap iY)).trans
        (integral_prod_mul (fun a => ∫ ω, X ω a ∂μ) fun b => ∫ ω, Y ω b ∂μ).symm
  · simp only [← integral_prod_mul]
    exact iXY.integral_prod_left

/-- The exchange of the two inner variables of `(α × β) × (γ × δ)` preserves the measure. -/
theorem measurePreserving_prodComm {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    (ν : Measure α) (κ : Measure β) (m : Measure γ) (n : Measure δ) [SFinite ν] [SFinite κ]
    [SFinite m] [SFinite n] :
    MeasurePreserving (fun q : (α × β) × γ × δ => ((q.1.1, q.2.1), q.1.2, q.2.2))
      ((ν.prod κ).prod (m.prod n)) ((ν.prod m).prod (κ.prod n)) := by
  have h1 := measurePreserving_prodAssoc ν κ (m.prod n)
  have h2 := (measurePreserving_prodAssoc κ m n).symm
  have h3 := (Measure.measurePreserving_swap (μ := κ) (ν := m)).prod (MeasurePreserving.id n)
  have h4 := measurePreserving_prodAssoc m κ n
  have h5 := (measurePreserving_prodAssoc ν m (κ.prod n)).symm
  exact h5.comp (((MeasurePreserving.id ν).prod (h4.comp (h3.comp h2))).comp h1)

end general

/-- Integrals over `[0,1)² × ℝ²` in the variables of (1.1): the second variable is a difference. -/
theorem measurePreserving_cell : MeasurePreserving (fun q : Plane × Plane => (q.2, q.2 + q.1))
    (volume.prod (volume.restrict unitCell)) ((volume.restrict unitCell).prod volume) :=
  (measurePreserving_prod_add (volume.restrict unitCell) (volume : Measure Plane)).comp
    Measure.measurePreserving_swap

/-- (5.7), for functions of four points with values in `[0,∞]`. -/
private theorem lintegral_exchange (hE : Bg.MeanExchange.Stmt)
    {h : (Plane × Plane) × Plane × Plane → ℝ≥0∞} (hm : Measurable h)
    (hs : ∀ (k : Fin 2 → ℤ) x y x' y', h ((x + latticePoint k, y + latticePoint k),
      x' + latticePoint k, y' + latticePoint k) = h ((x, y), x', y')) :
    ∫⁻ q, h q ∂(((volume.restrict unitCell).prod volume).prod (volume.prod volume)) =
      ∫⁻ q, h q ∂((volume.prod (volume.restrict unitCell)).prod (volume.prod volume)) := by
  have hH : Measurable fun p : Plane × Plane => ∫⁻ q, h (p, q) ∂(volume.prod volume) :=
    hm.lintegral_prod_right'
  have key := hE _ hH fun k => .of_forall fun p => by
    have h1 := lintegral_add_right_eq_self (μ := (volume.prod volume : Measure (Plane × Plane)))
      (fun q => h ((p.1 + latticePoint k, p.2 + latticePoint k), q))
      (latticePoint k, latticePoint k)
    rw [← h1]
    exact lintegral_congr fun q => hs k p.1 p.2 q.1 q.2
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hm.aemeasurable,
    lintegral_prod _ hH.aemeasurable, lintegral_prod_symm _ hH.aemeasurable]
  exact key

/-- (5.7), §5.2: if the law of the field `(D₁, D₂)` on pairs of points is invariant
under `ℤ²`, then the covariances of its two marginals have the same integral over `[0,1)² × ℝ²`. -/
theorem cov_exchange (hE : Bg.MeanExchange.Stmt) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D₁ D₂ : Ω → Plane × Plane → ℝ}
    (h₁ : Measurable (Function.uncurry D₁)) (h₂ : Measurable (Function.uncurry D₂))
    {A : ℝ≥0∞} (hA : A ≠ ∞)
    (a₁ : ∀ ω x, ∫⁻ y, ‖D₁ ω (x, y)‖ₑ ≤ A) (a₂ : ∀ ω x, ∫⁻ y, ‖D₂ ω (x, y)‖ₑ ≤ A)
    (b₁ : ∀ ω y, ∫⁻ x, ‖D₁ ω (x, y)‖ₑ ≤ A) (b₂ : ∀ ω y, ∫⁻ x, ‖D₂ ω (x, y)‖ₑ ≤ A)
    (hs : ∀ (k : Fin 2 → ℤ) x y x' y',
      cov[fun ω => D₁ ω (x + latticePoint k, y + latticePoint k),
        fun ω => D₂ ω (x' + latticePoint k, y' + latticePoint k); μ] =
      cov[fun ω => D₁ ω (x, y), fun ω => D₂ ω (x', y'); μ])
    (hd : ∫⁻ x in unitCell, ∫⁻ x', ∫⁻ y, ∫⁻ y',
      ‖cov[fun ω => D₁ ω (x, y), fun ω => D₂ ω (x', y'); μ]‖ₑ ≠ ∞) :
    Integrable (fun q : Plane × Plane => cov[fun ω => ∫ x, D₁ ω (x, q.2),
      fun ω => ∫ x, D₂ ω (x, q.2 + q.1); μ]) (volume.prod (volume.restrict unitCell)) ∧
    ∫ z, ∫ y in unitCell, cov[fun ω => ∫ x, D₁ ω (x, y), fun ω => ∫ x, D₂ ω (x, y + z); μ] =
      ∫ z, ∫ x in unitCell, cov[fun ω => ∫ y, D₁ ω (x, y),
        fun ω => ∫ y, D₂ ω (x + z, y); μ] := by
  set cell : Measure Plane := (volume : Measure Plane).restrict unitCell
  set v : Measure Plane := volume
  set g : (Plane × Plane) × Plane × Plane → ℝ := fun q =>
    cov[fun ω => D₁ ω q.1, fun ω => D₂ ω q.2; μ] with hg
  have mg : Measurable g := by
    have e₁ : Measurable fun q : Plane × Plane => ∫ ω, D₁ ω q ∂μ :=
      (h₁.stronglyMeasurable.integral_prod_left (μ := μ)).measurable
    have e₂ : Measurable fun q : Plane × Plane => ∫ ω, D₂ ω q ∂μ :=
      (h₂.stronglyMeasurable.integral_prod_left (μ := μ)).measurable
    have m : Measurable fun p : Ω × (Plane × Plane) × Plane × Plane =>
        (D₁ p.1 p.2.1 - ∫ ω, D₁ ω p.2.1 ∂μ) * (D₂ p.1 p.2.2 - ∫ ω, D₂ ω p.2.2 ∂μ) :=
      ((h₁.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
        (e₁.comp (measurable_fst.comp measurable_snd))).mul
      ((h₂.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).sub
        (e₂.comp (measurable_snd.comp measurable_snd)))
    exact (m.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  set m₁ := (cell.prod v).prod (v.prod v)
  set m₂ := (v.prod cell).prod (v.prod v)
  -- the rearrangements of the four points
  have r₁ : MeasurePreserving (fun q : (Plane × Plane) × Plane × Plane =>
      ((q.1.1, q.2.1), q.1.2, q.2.2)) ((cell.prod v).prod (v.prod v)) m₁ :=
    measurePreserving_prodComm cell v v v
  have r₂ : MeasurePreserving (fun q : (Plane × Plane) × Plane × Plane =>
      ((q.2.1, q.1.1), q.2.2, q.1.2)) ((cell.prod v).prod (v.prod v)) m₂ :=
    ((Measure.measurePreserving_swap (μ := cell) (ν := v)).prod
      (Measure.measurePreserving_swap (μ := v) (ν := v))).comp r₁
  -- integrability for the first order of the variables, and then for the second one
  have i₁ : Integrable g m₁ := by
    have mr : Measurable fun q : (Plane × Plane) × Plane × Plane =>
        ‖g ((q.1.1, q.2.1), q.1.2, q.2.2)‖ₑ := mg.enorm.comp r₁.measurable
    refine ⟨mg.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← r₁.lintegral_comp mg.enorm, lintegral_prod _ mr.aemeasurable,
      lintegral_prod _ mr.lintegral_prod_right'.aemeasurable]
    refine lt_of_le_of_lt (le_of_eq ?_) hd.lt_top
    refine lintegral_congr fun x => lintegral_congr fun x' => ?_
    exact lintegral_prod _ (mr.comp measurable_prodMk_left).aemeasurable
  have ex : ∀ φ : ℝ → ℝ≥0∞, Measurable φ → ∫⁻ q, φ (g q) ∂m₁ = ∫⁻ q, φ (g q) ∂m₂ := fun φ hφ =>
    lintegral_exchange hE (hφ.comp mg) fun k x y x' y' => congrArg φ (hs k x y x' y')
  have i₂ : Integrable g m₂ := by
    refine ⟨mg.aestronglyMeasurable, ?_⟩
    have := i₁.hasFiniteIntegral
    rwa [HasFiniteIntegral, ex (fun t => ‖t‖ₑ) measurable_enorm] at this
  have e : ∫ q, g q ∂m₁ = ∫ q, g q ∂m₂ := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part i₁,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part i₂,
      ex ENNReal.ofReal ENNReal.measurable_ofReal,
      ex (fun t => ENNReal.ofReal (-t)) (ENNReal.measurable_ofReal.comp measurable_neg)]
  -- the marginals
  have c₁ (x x' : Plane) :
      cov[fun ω => ∫ y, D₁ ω (x, y) ∂v, fun ω => ∫ y, D₂ ω (x', y) ∂v; μ] =
      ∫ q, g ((x, q.1), x', q.2) ∂(v.prod v) :=
    cov_integral (X := fun ω y => D₁ ω (x, y)) (Y := fun ω y => D₂ ω (x', y))
      (h₁.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      (h₂.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))) hA
      (fun ω => a₁ ω x) fun ω => a₂ ω x'
  have c₂ (y y' : Plane) :
      cov[fun ω => ∫ x, D₁ ω (x, y) ∂v, fun ω => ∫ x, D₂ ω (x, y') ∂v; μ] =
      ∫ q, g ((q.1, y), q.2, y') ∂(v.prod v) :=
    cov_integral (X := fun ω x => D₁ ω (x, y)) (Y := fun ω x => D₂ ω (x, y'))
      (h₁.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
      (h₂.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))) hA
      (fun ω => b₁ ω y) fun ω => b₂ ω y'
  have j₁ : Integrable (fun p : Plane × Plane => ∫ q, g ((p.1, q.1), p.2, q.2)
      ∂(v.prod v)) (cell.prod v) :=
    (r₁.integrable_comp_of_integrable i₁).integral_prod_left
  have j₂ : Integrable (fun p : Plane × Plane => ∫ q, g ((q.1, p.1), q.2, p.2)
      ∂(v.prod v)) (cell.prod v) :=
    (r₂.integrable_comp_of_integrable i₂).integral_prod_left
  simp only [c₁, c₂]
  have k₁ := measurePreserving_cell.integrable_comp_of_integrable j₁
  have k₂ := measurePreserving_cell.integrable_comp_of_integrable j₂
  refine ⟨k₂, ?_⟩
  have t₁ := integral_prod _ k₁
  have t₂ := integral_prod _ k₂
  have s (F : Plane × Plane → ℝ) (hF : AEStronglyMeasurable F (cell.prod v)) :
      ∫ q : Plane × Plane, F (q.2, q.2 + q.1) ∂(v.prod cell) =
        ∫ p, F p ∂(cell.prod v) := by
    rw [← measurePreserving_cell.map_eq, integral_map measurePreserving_cell.aemeasurable
      (by rwa [measurePreserving_cell.map_eq])]
  have s₁ := s _ j₁.aestronglyMeasurable
  have s₂ := s _ j₂.aestronglyMeasurable
  have u₁ : ∫ p : Plane × Plane, ∫ q, g ((p.1, q.1), p.2, q.2) ∂(v.prod v)
      ∂(cell.prod v) = ∫ q, g q ∂m₁ := by
    rw [← r₁.map_eq, integral_map r₁.aemeasurable mg.aestronglyMeasurable]
    exact (integral_prod _ (r₁.integrable_comp_of_integrable i₁)).symm
  have u₂ : ∫ p : Plane × Plane, ∫ q, g ((q.1, p.1), q.2, p.2) ∂(v.prod v)
      ∂(cell.prod v) = ∫ q, g q ∂m₂ := by
    rw [← r₂.map_eq, integral_map r₂.aemeasurable mg.aestronglyMeasurable]
    exact (integral_prod _ (r₂.integrable_comp_of_integrable i₂)).symm
  exact t₂.symm.trans ((s₂.trans (u₂.trans (e.symm.trans (u₁.symm.trans s₁.symm)))).trans t₁)

end PlanarDrift
