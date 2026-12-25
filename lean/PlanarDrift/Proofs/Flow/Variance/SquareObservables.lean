module

public import PlanarDrift.Proofs.Flow.Variance.SquareObservablesBasic
public import PlanarDrift.Proofs.Flow.Units.Cell
public import PlanarDrift.Proofs.Model.Covariance.Symmetry
public import PlanarDrift.Proofs.Model.Resolvent.Affine
public import PlanarDrift.Statements.Flow.Variance

/-! Target `Flow.SquareObservables.Stmt` (Proposition 7.14, §7.10, "by stationarity and isotropy"):
`meanSquare` is the integral of a finite quantity, and each component of the mean displacement
contributes one half of it, also over `□_0`. Stationarity under `ℤ²` moves the open square to the
unit cell, and the exchange of the two axes (P3) exchanges the components. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.SquareObservables

variable {η r : ℝ}

/-- The square of the `i`-th component of the mean displacement. -/
private noncomputable def part (η r : ℝ) (i : Fin 2) (b : Drift) (x : Plane) : ℝ≥0∞ :=
  ‖resolventMean η b r (fun y => y i) x - x i‖ₑ ^ 2

private theorem measurable_part (hη : 0 ≤ η) (hr : 0 < r) (i : Fin 2) :
    Measurable fun q : Drift × Plane => part η r i q.1 q.2 := by
  have h1 : Measurable fun y : Plane => y i := by fun_prop
  have h2 := measurable_mean hη hr h1
  have h3 : Measurable fun q : Drift × Plane => q.2 i := by fun_prop
  exact ((h2.sub h3).enorm).pow_const 2

private theorem square_eq_sum (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (x : Plane) :
    ‖resolventMean η b r (fun y => y) x - x‖ₑ ^ 2 = part η r 0 b x + part η r 1 b x := by
  simp only [part, ← mean_apply hη hr, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply]

/-- The mean of a shifted drift. -/
private theorem part_shift (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (z x : Plane) (i : Fin 2) :
    part η r i b (x + z) = part η r i (Drift.shift z b) x := by
  have hL := Resolvent.Law.proof
  have := FlowUnits.isProb_law hL hη hr (Drift.shift z b) x
  have h1 : resolventMean η b r (fun y => y i) (x + z) =
      resolventMean η (Drift.shift z b) r (fun y => y i) x + z i := by
    rw [resolventMean, resolventMean,
      FlowUnits.law_shift Resolvent.Affine.proof η b hr,
      integral_map (by fun_prop) (by fun_prop)]
    simp only [PiLp.add_apply]
    rw [integral_add (FlowUnits.integrable_coord hL hη hr _ x i) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  rw [part, part, h1, PiLp.add_apply, add_sub_add_right_eq_sub]

/-- The exchange of the axes. -/
private theorem part_exchange (hr : 0 < r) {O : Plane ≃ₗᵢ[ℝ] Plane}
    (hO : ∀ v, O v 0 = v 1 ∧ O v 1 = v 0) (b : Drift) (x : Plane) :
    part η r 0 b (O x) = part η r 1 (Drift.conj O b) x := by
  have h := (Resolvent.Affine.proof η r 1 b (fun y => O.symm (b (O y))) O 0 hr one_pos
    b.measurable_coe b.norm_value_le (by simp)).2 x
  simp only [one_smul, one_mul, div_one, zero_add] at h
  have h1 : resolventMean η b r (fun y => y 0) (O x) =
      resolventMean η (Drift.conj O b) r (fun y => y 1) x := by
    rw [resolventMean, resolventMean, h, integral_map O.continuous.measurable.aemeasurable
      (by fun_prop), resolventLaw_congr (Drift.conj_ae_eq b O)]
    simp only [(hO _).1]
  rw [part, part, h1, (hO x).1]

/-- The integral over the cell of the `i`-th part. -/
private noncomputable def total (μ : Measure Drift) (η r : ℝ) (i : Fin 2) : ℝ≥0∞ :=
  ∫⁻ b : Drift, (∫⁻ x in unitCell, part η r i b x) ∂μ

private theorem measurable_inner (hη : 0 ≤ η) (hr : 0 < r) (i : Fin 2) :
    Measurable fun b : Drift => ∫⁻ x in unitCell, part η r i b x :=
  Measurable.lintegral_prod_right' (ν := volume.restrict unitCell)
    (f := fun q : Drift × Plane => part η r i q.1 q.2) (measurable_part hη hr i)

private theorem total_zero_eq_one {μ : Measure Drift} {Q : ℝ} (hμ : IsDriftLaw μ Q)
    (hη : 0 ≤ η) (hr : 0 < r) : total μ η r 0 = total μ η r 1 := by
  obtain ⟨O, hO, -, hOsq⟩ := CovFields.exists_exchange
  have hcell : O ⁻¹' unitCell = unitCell := by
    ext y
    simp only [mem_preimage, unitCell, mem_ofPred_eq, Fin.forall_fin_two, hO]
    exact and_comm
  have h1 (b : Drift) : ∫⁻ x in unitCell, part η r 0 b x =
      ∫⁻ x in unitCell, part η r 1 (Drift.conj O b) x := by
    rw [← O.measurePreserving.setLIntegral_comp_preimage_emb
      O.toHomeomorph.measurableEmbedding (fun x => part η r 0 b x) unitCell, hcell]
    exact lintegral_congr fun x => part_exchange hr hO b x
  have hp : MeasurePreserving (Drift.conj O) μ μ :=
    ⟨(Drift.continuous_conj O).measurable, hμ.isotropic O hOsq⟩
  rw [total, total]
  simp only [h1]
  exact hp.lintegral_comp (measurable_inner hη hr 1)

private theorem openSquare_eq_total {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ}
    (hμ : IsDriftLaw μ Q) (hη : 0 ≤ η) (hr : 0 < r) (i : Fin 2) :
    ∫⁻ b : Drift, (∫⁻ x in openSquare 0 1, part η r i b x) ∂μ = total μ η r i := by
  have hper (k : Fin 2 → ℤ) (x : Plane) :
      ∫⁻ b : Drift, part η r i b (x + latticePoint k) ∂μ = ∫⁻ b : Drift, part η r i b x ∂μ := by
    rw [← FlowUnits.lintegral_shift hμ k fun b => part η r i b x]
    exact lintegral_congr fun b => part_shift hη hr b _ x i
  have hm := measurable_part hη hr i
  exact (lintegral_lintegral_swap hm.aemeasurable).trans
    ((FlowUnits.setLIntegral_openSquare hper).trans
      (lintegral_lintegral_swap hm.aemeasurable).symm)

end SquareObservables

open SquareObservables in
/-- **Target `Flow.SquareObservables`** (§7.10). -/
theorem Flow.SquareObservables.proof : Flow.SquareObservables.Stmt := by
  intro μ _ Q hμ a K ha hK
  obtain ⟨A, hA⟩ := FlowUnits.secondMom_le Resolvent.Law.proof ha hK
  have hfin : ∫⁻ b : Drift, (∫⁻ x in unitCell,
      ‖resolventMean a b K (fun y => y) x - x‖ₑ ^ 2) ∂μ ≠ ∞ :=
    lintegral_cell_ne_top ENNReal.ofReal_ne_top
      fun b x => (square_le ha hK b x).trans (hA b x)
  have hsum : ∫⁻ b : Drift, (∫⁻ x in unitCell,
      ‖resolventMean a b K (fun y => y) x - x‖ₑ ^ 2) ∂μ = total μ a K 0 + total μ a K 1 := by
    rw [total, total, ← lintegral_add_left (measurable_inner ha hK 0)]
    refine lintegral_congr fun b => ?_
    have hm : Measurable fun x => part a K 0 b x := by
      have h := (measurable_part ha hK 0).comp (measurable_prodMk_left (x := b) (β := Plane))
      simp only [Function.comp_def] at h
      exact h
    rw [← lintegral_add_left hm]
    exact lintegral_congr fun x => square_eq_sum ha hK b x
  have h01 := total_zero_eq_one hμ ha hK
  have htot (i : Fin 2) : total μ a K i = total μ a K 0 := by
    fin_cases i
    · rfl
    · exact h01.symm
  have h0 : total μ a K 0 ≠ ∞ := by
    refine ne_top_of_le_ne_top hfin ?_
    rw [hsum]
    exact le_self_add
  refine ⟨hfin, fun i => ?_⟩
  refine (openSquare_eq_total hμ ha hK i).trans ?_
  rw [htot i, meanSquare, hsum, ← h01, ENNReal.toReal_add h0 h0,
    add_self_div_two, ENNReal.ofReal_toReal h0]

end PlanarDrift
