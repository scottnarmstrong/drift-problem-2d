module

public import PlanarDrift.Proofs.Closing.Theorems
public import PlanarDrift.Proofs.Corollary.AlmostEverywhere
public import PlanarDrift.Proofs.Corollary.ConstantsOfLaw

/-! The two corollaries of Theorems A and B without hypotheses. -/

public section

open MeasureTheory Set

namespace PlanarDrift

universe u

/-- Theorems A and B for a field with `|b ω| ≤ 1` almost everywhere, for every realization `ω`:
The estimate (1.3) for `b` itself, Theorem B for its representative `cutOne b`. -/
theorem theoremB_ae (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane) (Q : ℝ) (hb : IsRandomDriftAE P b Q)
    (hbound : ∀ ω, ∀ᵐ x, ‖b ω x‖ ≤ 1) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ ahom : ℝ → ℝ, HomogenizesTo P b η₀ ahom ∧
      ∃ C : ℝ, ∀ η ∈ Ioc 0 η₀, FlowsTo P (cutOne b) Q η C (ahom η) :=
  theoremB_ae_of TheoremB.proof Ω P b Q hb hbound

/-- The constants of Theorems A and B depend only on `Q` and the law of the drift. -/
theorem constantsOfLaw : ConstantsOfLaw.{u} := constantsOfLaw_of Drift.TheoremB.proof

end PlanarDrift
