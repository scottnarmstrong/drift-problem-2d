module

public import PlanarDrift.Statements.Residual.Completion
public import PlanarDrift.Proofs.Bg.CondOp.CondLaw
public import PlanarDrift.Proofs.Model.SetupMaps
import PlanarDrift.Proofs.Bg.Spaces.Test

/-! Proofs of `Residual.CompletionExists`, `Residual.CompletionAverage` and `Residual.LocalMean`
(§11.2, §11.4, §11.5, §12.5): the conditional law of the drift given the drift in
a halo is carried by the drifts which are equal in the halo; averages over it. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace ResidualTests

instance isMarkovKernel_condLaw (μ : Measure Drift) [IsFiniteMeasure μ] (U : Set Plane) :
    IsMarkovKernel (Drift.condLaw μ U) :=
  inferInstanceAs (IsMarkovKernel (condDistrib id (Drift.cut U) μ))

theorem isOpen_halo (N : ℕ) (s : ℝ) (x : Plane) : IsOpen (halo N s x) :=
    Spaces.isOpen_openSquare _ _

end ResidualTests

open ResidualTests

theorem Residual.CompletionExists.proof : Residual.CompletionExists.Stmt := by
  intro μ _
  have key : ∀ U : Set Plane, MeasurableSet U →
      ∀ᵐ b ∂μ, ∀ᵐ d ∂Drift.condLaw μ U (Drift.cut U b), Drift.AgreeOn U b d := by
    intro U hU
    have h := (Bg.CondLaw.proof Drift Drift μ (Drift.cut U) (Drift.continuous_cut hU).measurable).1
    filter_upwards [h] with b hb
    filter_upwards [hb] with d hd using (Drift.cut_eq_cut_iff hU b d).1 hd.symm
  refine ⟨key, fun Q η P δ s N x hg => ?_⟩
  filter_upwards [key _ (isOpen_halo N s x).measurableSet] with b hb hl
  by_contra hc
  push Not at hc
  have h0 : Drift.condLaw μ (halo N s x) (Drift.cut (halo N s x) b)
      (goodHalo μ Q η P N δ s x) = 0 :=
    measure_mono_null (fun d hd ha => hc d ⟨ha, hd⟩) (ae_iff.1 hb)
  have h1 : ENNReal.ofReal (1 - coupling η Q s ^ 2) ≤ 0 := h0 ▸ hl
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
  linarith

theorem Residual.CompletionAverage.proof : Residual.CompletionAverage.Stmt := by
  intro μ _ U b hκ G F Φ ε hG hF h
  set κ := Drift.condLaw μ U (Drift.cut U b)
  have hae : ∀ᵐ d ∂κ.restrict G, ‖Φ - F d‖ ≤ ε := by
    rw [ae_restrict_iff' hG]
    filter_upwards [hκ] with d hd hdG using h d hdG hd
  have hint : Integrable (fun d => Φ - F d) (κ.restrict G) :=
    Integrable.of_bound ((measurable_const.sub hF).aestronglyMeasurable) ε hae
  have hintF : Integrable F (κ.restrict G) :=
    ((integrable_const Φ).sub hint).congr (.of_forall fun d => by simp)
  have e : κ.real G * Φ - ∫ d in G, F d ∂κ = ∫ d in G, (Φ - F d) ∂κ := by
    rw [integral_sub (integrable_const Φ) hintF]
    simp
  change |κ.real G * Φ - ∫ d in G, F d ∂κ| ≤ ε * κ.real G
  rw [e, ← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const hae

theorem Residual.LocalMean.proof : Residual.LocalMean.Stmt := by
  intro E _ _ _ _ _ μ _ U G hU hG
  have hcut := (Drift.continuous_cut hU).measurable
  have joint : ∀ (Z : Type) [MeasurableSpace Z] (F : Drift → Z → E),
      Measurable (Function.uncurry F) → Measurable fun q : Drift × Z =>
        ∫ d in G, F d q.2 ∂(Drift.condLaw μ U q.1) := by
    intro Z _ F hF
    let κ' : Kernel (Drift × Z) Drift := (Drift.condLaw μ U).comap Prod.fst measurable_fst
    have e : (fun q : Drift × Z => ∫ d in G, F d q.2 ∂(Drift.condLaw μ U q.1)) =
        fun q : Drift × Z => ∫ d, G.indicator (fun d => F d q.2) d ∂(κ' q) := by
      funext q
      rw [integral_indicator hG]; rfl
    rw [e]
    refine StronglyMeasurable.measurable ?_
    refine StronglyMeasurable.integral_kernel_prod_right' (κ := κ')
      (f := fun p : (Drift × Z) × Drift => G.indicator (fun d => F d p.1.2) p.2) ?_
    refine Measurable.stronglyMeasurable ?_
    have h1 : Measurable fun p : (Drift × Z) × Drift => F p.2 p.1.2 :=
      hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact h1.indicator (measurable_snd hG)
  refine ⟨fun F hF => ?_, fun Z _ F hF => ?_, fun F B hB h b => ?_, fun F hF hi => ?_, ?_⟩
  · have h1 := joint Unit (fun d _ => F d) (hF.comp measurable_fst)
    exact (h1.comp (measurable_id.prodMk (measurable_const (a := ())))).comp
      (comap_measurable (Drift.cut U))
  · exact (joint Z F hF).comp ((hcut.comp measurable_fst).prodMk measurable_snd)
  · refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) h).trans ?_
    exact mul_le_of_le_one_right hB measureReal_le_one
  · have hi' : Integrable (G.indicator F) μ := (integrable_indicator_iff hG).2 hi
    have h1 : μ[G.indicator F | Drift.sigma U] =ᵐ[μ] Drift.localMean μ U G F := by
      refine (condExp_ae_eq_integral_condDistrib_id hcut hi').trans (.of_forall fun b => ?_)
      exact integral_indicator hG
    refine ⟨integrable_condExp.congr h1, h1.symm, ?_⟩
    rw [← integral_congr_ae h1, integral_condExp (Drift.sigma_le hU), integral_indicator hG]
  · have h1 := compProd_map_condDistrib (X := Drift.cut U) (Y := id) (μ := μ) hcut.aemeasurable
      aemeasurable_id
    have h2 := congrArg (fun ν => ν (univ ×ˢ G)) h1
    rw [Measure.compProd_apply_prod .univ hG, Measure.map_apply (hcut.prodMk measurable_id)
      (MeasurableSet.univ.prod hG), Measure.restrict_univ,
      lintegral_map (Kernel.measurable_coe _ hG) hcut] at h2
    refine h2.trans (congrArg μ ?_)
    ext; simp

end PlanarDrift
