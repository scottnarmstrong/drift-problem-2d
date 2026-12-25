module

public import PlanarDrift.Proofs.Closing.Process
public import PlanarDrift.Proofs.Closing.Sharp2
public import PlanarDrift.Proofs.Corollary.MainAlmostEverywhere
public import PlanarDrift.Proofs.Corollary.MainConstantsOfLaw

/-! The corollaries of the main theorems without hypotheses (`docs/theorems.md`, rows 1 and 4):
the constants depend only on the law of the drift, and fields bounded by one almost everywhere. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

universe u

/-- Theorems A, B, C and the estimate (1.3) with constants which depend only on the law. -/
theorem mainConstantsOfLaw : MainConstantsOfLaw.{u} :=
  mainConstantsOfLaw_of Drift.MainTheorems.proof Process.ParticleKernel.proof Process.Running.proof

/-- Theorems A, B, C and the estimate (1.3) for a field which is bounded by one almost everywhere.
The particle of Theorem B is that of the field cut off to `0` where it is larger than one. -/
theorem mainTheorems_ae {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane) (Q : ℝ) (hb : IsRandomDriftAE P b Q) (h1 : ∀ ω, ∀ᵐ x, ‖b ω x‖ ≤ 1) :
    ∃ η₀ C₀ C : ℝ, 0 < η₀ ∧ ∃ (ahom : ℝ → ℝ) (X : ℝ → Ω → ℝ≥0∞),
      HomogenizesAbove P b η₀ C₀ ahom X ∧ HomogenizesTo P b η₀ ahom ∧
      (∀ η ∈ Ioc 0 η₀, FlowsTo P (cutOne b) Q η C (ahom η)) ∧ SharpRate P b η₀ :=
  mainTheorems_ae_of MainTheorems.proof Ω P b Q hb h1

end PlanarDrift
