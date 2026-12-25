module

public import Mathlib.Probability.Kernel.CondDistrib

/-! Background, nodes `b.condlaw`, `b.conddistrib` and `b.polish.lp`: the conditional law of the
drift, given the drift in a set, §11.2. It is used for locally good squares and their
completions (§11.2, §11.3, §11.4, §12.5).

The space of drifts is standard Borel (`Defs/Space.lean`, where `b.polish.lp` is proved as an
instance), and `Drift.condLaw μ U` is `condDistrib id (cut U) μ` of Mathlib. The statement is about
`condDistrib id Y μ` for any measurable `Y`. Such a kernel is determined only for almost every
value of `Y`, so each clause holds outside a null set; the null set of the first clause does not
depend on an event or a function. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PlanarDrift

/-- `b.condlaw`. Let `κ` be the conditional law of a point `d` of a standard Borel space, given `Y
d`. For almost every `d` the law `κ (Y d)` is carried by the points `d'` with `Y d' = Y d`. Every
integrable `F` is integrable for almost every `κ (Y d)`, and the integral is the conditional
expectation of `F` given `Y`. The conditional probability of an event is the case of an indicator.
Proof: `compProd_map_condDistrib` and `condExp_ae_eq_integral_condDistrib_id` of Mathlib; the first
clause is proved directly. -/
def Bg.CondLaw.Stmt : Prop :=
  ∀ (D E : Type) [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D] [mE : MeasurableSpace E]
    [StandardBorelSpace E] (μ : Measure D) [IsProbabilityMeasure μ] (Y : D → E), Measurable Y →
    (∀ᵐ d ∂μ, ∀ᵐ d' ∂(condDistrib id Y μ (Y d)), Y d' = Y d) ∧
    ∀ F : D → ℝ, Integrable F μ →
      (∀ᵐ d ∂μ, Integrable F (condDistrib id Y μ (Y d))) ∧
      μ[F | mE.comap Y] =ᵐ[μ] fun d => ∫ d', F d' ∂(condDistrib id Y μ (Y d))

end PlanarDrift
