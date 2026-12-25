module

public import PlanarDrift.Statements.Bg.ProbCond

/-! Proof of `PlanarDrift.Bg.CondLaw.Stmt`, nodes `b.condlaw`, `b.conddistrib` and `b.polish.lp`,
§11.2. The first clause is the disintegration `compProd_map_condDistrib`: the joint law of
`(Y d, d)` is carried by the graph of `Y`. The second clause is
`Integrable.condDistrib_ae` and `condExp_ae_eq_integral_condDistrib_id` of Mathlib. -/

public section

open MeasureTheory ProbabilityTheory

namespace PlanarDrift

theorem Bg.CondLaw.proof : Bg.CondLaw.Stmt := by
  intro D E _ _ _ mE _ μ _ Y hY
  refine ⟨?_, fun F hF => ⟨?_, ?_⟩⟩
  · have hS : MeasurableSet {p : E × D | Y p.2 = p.1} :=
      measurableSet_eq_fun (hY.comp measurable_snd) measurable_fst
    have h1 : ∀ᵐ p ∂(μ.map fun d => (Y d, id d)), Y p.2 = p.1 :=
      (ae_map_iff (hY.prodMk measurable_id).aemeasurable hS).2 (.of_forall fun _ => rfl)
    rw [← compProd_map_condDistrib (X := Y) (Y := id) (μ := μ) hY.aemeasurable
      aemeasurable_id] at h1
    exact ae_of_ae_map hY.aemeasurable (Measure.ae_ae_of_ae_compProd h1)
  · exact Integrable.condDistrib_ae (X := Y) (Y := id) (f := fun p : E × D => F p.2)
      hY.aemeasurable aemeasurable_id (hF.comp_snd_map_prodMk hY.aemeasurable)
  · exact condExp_ae_eq_integral_condDistrib_id hY hF

end PlanarDrift
