module

public import PlanarDrift.Statements.Flow.Corrections
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Flow.Space.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import PlanarDrift.Proofs.Flow.Series.Weights
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Flow.MeanCorrection.Stmt` (`x.s7.meanop`, `u.s7.corrections`, §7.2): the mean of the
corrections, the centred corrections, stationarity and independence at a distance. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open PlanarDrift.FlowSeries (latticePoint_add)

namespace PlanarDrift.FlowSpace

private theorem shift_shift (z x : Fin 2 → ℤ) (b : Drift) :
    Drift.shift (latticePoint z) (Drift.shift (latticePoint x) b) =
      Drift.shift (latticePoint (z + x)) b := by
  refine Drift.ext_ae ?_
  filter_upwards [Drift.shift_ae_eq (Drift.shift (latticePoint x) b) (latticePoint z),
    (measurePreserving_add_right volume (latticePoint z)).quasiMeasurePreserving.ae
      (Drift.shift_ae_eq b (latticePoint x)), Drift.shift_ae_eq b (latticePoint (z + x))]
    with y h1 h2 h3
  rw [h1, h2, h3, latticePoint_add, add_assoc]

private theorem cut_shift_cut {U W : Set Plane} (hU : MeasurableSet U) (hW : MeasurableSet W)
    (z : Plane) (h : ∀ y ∈ U, y + z ∈ W) (b : Drift) :
    Drift.cut U (Drift.shift z (Drift.cut W b)) = Drift.cut U (Drift.shift z b) := by
  refine (Drift.cut_eq_cut_iff hU _ _).2 ((ae_restrict_iff' hU).2 ?_)
  filter_upwards [Drift.shift_ae_eq (Drift.cut W b) z, Drift.shift_ae_eq b z,
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae (Drift.cut_ae_eq b hW)]
    with y h1 h2 h3 hy
  rw [h1, h2, h3, indicator_of_mem (h y hy)]

/-- The composition with a linear isometry on `L²(ℝ²)`. -/
private noncomputable def compL2 (O : Plane ≃ₗᵢ[ℝ] Plane) :
    Lp ℝ 2 (volume : Measure Plane) →L[ℝ] Lp ℝ 2 (volume : Measure Plane) :=
  (Lp.compMeasurePreservingₗᵢ ℝ O O.measurePreserving).toContinuousLinearMap

private theorem compL2_ae (O : Plane ≃ₗᵢ[ℝ] Plane) (f : Lp ℝ 2 (volume : Measure Plane)) :
    compL2 O f =ᵐ[volume] f ∘ O :=
  Lp.coeFn_compMeasurePreserving f O.measurePreserving

private theorem commutesWith_iff {ℓ : ℝ} {O : Plane ≃ₗᵢ[ℝ] Plane}
    {T T' : LocalSpace ℓ →L[ℝ] SourceSpace} {h h' : LocalSpace ℓ} :
    (T' h').fn =ᵐ[volume] (T h).fn ∘ O ↔ sourceL2 (T' h') = compL2 O (sourceL2 (T h)) := by
  have h1 := O.measurePreserving.quasiMeasurePreserving.ae_eq_comp (sourceL2_ae (T h))
  constructor
  · intro h2
    exact Lp.ext (((sourceL2_ae _).trans h2).trans (h1.symm.trans (compL2_ae O _).symm))
  · intro h2
    have h3 := compL2_ae O (sourceL2 (T h))
    rw [← h2] at h3
    exact (sourceL2_ae _).symm.trans (h3.trans h1)

end PlanarDrift.FlowSpace

namespace PlanarDrift

open FlowSpace in
theorem Flow.MeanCorrection.proof : Flow.MeanCorrection.Stmt := by
  intro μ _ Q hμ ℓ A D hℓ hD
  have hcs (z : Fin 2 → ℤ) : Continuous (Drift.shift (latticePoint z)) := Drift.continuous_shift _
  have hint : Integrable D μ :=
    Integrable.of_bound hD.measurable.aestronglyMeasurable A (.of_forall hD.norm_le)
  have hzm (z : Fin 2 → ℤ) : StronglyMeasurable fun b => correctionAt D b z :=
    hD.measurable.comp_measurable (hcs z).measurable
  have hzi (z : Fin 2 → ℤ) : Integrable (fun b => correctionAt D b z) μ :=
    Integrable.of_bound (hzm z).aestronglyMeasurable A (.of_forall fun b => hD.norm_le _)
  have hT : ‖∫ b, D b ∂μ‖ ≤ A := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hD.norm_le)
  have hT1 : (∫ b, D b ∂μ) (LocalSpace.one ℓ) = 0 := by
    rw [ContinuousLinearMap.integral_apply hint]
    simp [hD.one]
  have hinv (z : Fin 2 → ℤ) : ∫ b, correctionAt D b z ∂μ = ∫ b, D b ∂μ := by
    have h := integral_map (μ := μ) (hcs z).measurable.aemeasurable (f := D)
      (by rw [hμ.stationary z]; exact hD.measurable.aestronglyMeasurable)
    rw [hμ.stationary z] at h
    exact h.symm
  refine ⟨⟨hint, hT, hT1, ?_⟩, fun z => ⟨hzm z, hzi z, fun b => ⟨hD.norm_le _, ?_, hD.one _, ?_⟩,
    ?_⟩, fun x => ⟨hμ.stationary x, .of_forall fun b z => ?_⟩, ?_⟩
  · intro O hO h h' hh
    rw [commutesWith_iff]
    have hc := Drift.continuous_conj O
    have h1 := integral_map (μ := μ) hc.measurable.aemeasurable (f := D)
      (by rw [hμ.isotropic O hO]; exact hD.measurable.aestronglyMeasurable)
    rw [hμ.isotropic O hO] at h1
    have hint' : Integrable (fun b => D (Drift.conj O b)) μ :=
      Integrable.of_bound (hD.measurable.comp_measurable hc.measurable).aestronglyMeasurable A
        (.of_forall fun b => hD.norm_le _)
    have h2 : sourceL2 ((∫ b, D b ∂μ) h') = ∫ b, sourceL2 (D (Drift.conj O b) h') ∂μ := by
      rw [h1, ContinuousLinearMap.integral_apply hint', ContinuousLinearMap.integral_comp_comm]
      exact hint'.apply_continuousLinearMap h'
    have h3 : compL2 O (sourceL2 ((∫ b, D b ∂μ) h)) =
        ∫ b, compL2 O (sourceL2 (D b h)) ∂μ := by
      have hi := hint.apply_continuousLinearMap h
      rw [ContinuousLinearMap.integral_apply hint, ← ContinuousLinearMap.integral_comp_comm _ hi,
        ← ContinuousLinearMap.integral_comp_comm _ (sourceL2.integrable_comp hi)]
    rw [h2, h3]
    refine integral_congr_ae (.of_forall fun b => ?_)
    exact commutesWith_iff.1 (hD.symm O hO b h h' hh)
  · calc ‖centredAt μ D b z‖ ≤ ‖correctionAt D b z‖ + ‖∫ d, D d ∂μ‖ := norm_sub_le _ _
      _ ≤ A + A := add_le_add (hD.norm_le _) hT
      _ = 2 * A := by ring
  · rw [centredAt, sub_apply, hT1, sub_zero]
    exact hD.one _
  · simp only [centredAt]
    rw [integral_sub (hzi z) (integrable_const _), hinv z]
    simp
  · rw [correctionAt, correctionAt, shift_shift]
  · intro I J hIJ
    have ho (I : Set (Fin 2 → ℤ)) : IsOpen (⋃ z ∈ I, openSquare (latticePoint z) (ℓ : ℝ)) :=
      isOpen_biUnion fun z _ => LocalSpace.isOpen_square _ _
    have hcut (I : Set (Fin 2 → ℤ)) : ∀ z ∈ I, ∀ b, correctionAt D
        (Drift.cut (⋃ z ∈ I, openSquare (latticePoint z) (ℓ : ℝ)) b) z = correctionAt D b z := by
      intro z hz b
      rw [correctionAt, correctionAt, ← hD.local_eq, cut_shift_cut
        (LocalSpace.isOpen_square _ _).measurableSet (ho I).measurableSet, hD.local_eq]
      intro y hy
      refine mem_biUnion hz fun i => ?_
      simpa using hy i
    refine ⟨_, _, ho I, ho J, hμ.independent _ _ (ho I) (ho J) ?_, hcut I, hcut J⟩
    intro u hu v hv
    obtain ⟨x, hx, hux⟩ := mem_iUnion₂.1 hu
    obtain ⟨y, hy, hvy⟩ := mem_iUnion₂.1 hv
    obtain ⟨i, hi⟩ : ∃ i, (ℓ : ℝ) < ‖(x - y) i‖ := by
      by_contra hcon
      push Not at hcon
      exact absurd (hIJ x hx y hy) (not_lt.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 hcon))
    have hi1 : (ℓ : ℝ) + 1 ≤ |(x i : ℝ) - y i| := by
      have h1 : (ℓ : ℤ) < |x i - y i| := by
        rw [Pi.sub_apply, Int.norm_eq_abs] at hi
        exact_mod_cast hi
      exact_mod_cast h1
    have h1 := hux i
    have h2 := hvy i
    have h3 := Hoelder.abs_apply_le_norm (u - v) i
    rw [dist_eq_norm]
    refine le_trans ?_ h3
    simp only [latticePoint, PiLp.sub_apply] at h1 h2 ⊢
    have h4 : |(x i : ℝ) - y i| ≤ |u i - x i| + |u i - v i| + |v i - y i| := by
      have e : (x i : ℝ) - y i = -(u i - x i) + (u i - v i) + (v i - y i) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
      rw [abs_neg]
    linarith

end PlanarDrift
