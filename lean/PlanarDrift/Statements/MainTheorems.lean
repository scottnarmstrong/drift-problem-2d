module

public import PlanarDrift.Statements.Main

/-! **Theorems A, B and C and the estimate (1.3) together.** The main theorems are in
`Statements/Main.lean`. This statement says that they hold with the same constants. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarDrift

universe u

/-- **Theorems A, B and C and the estimate (1.3) together**, with one `η₀` and one number `ahom η`
for each `η`: "with `ahom` as in Theorem A" (§1.4), "the solutions `u_R` of Theorem A" (§1.4). -/
def MainTheorems.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane) (Q : ℝ), IsRandomDrift P b Q →
    ∃ η₀ C₀ C : ℝ, 0 < η₀ ∧ ∃ (ahom : ℝ → ℝ) (X : ℝ → Ω → ℝ≥0∞),
      HomogenizesAbove P b η₀ C₀ ahom X ∧ HomogenizesTo P b η₀ ahom ∧
      (∀ η ∈ Ioc 0 η₀, FlowsTo P b Q η C (ahom η)) ∧ SharpRate P b η₀

end PlanarDrift
