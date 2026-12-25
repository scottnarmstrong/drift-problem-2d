module

public import PlanarDrift.Defs.Gauge
public import PlanarDrift.Defs.Space
public import PlanarDrift.Defs.Coupling
public import PlanarDrift.Defs.Drift

/-! The running quantities `ā_r`, `Q_r`, `ĝ_r` of a law on the space of drifts, defined by the
resolvent alone, and the numbers `g_r` (`x.model.running`, `x.model.g`; §1.4).

Here `μ` is a probability measure on `Drift` with `IsDriftLaw μ Q`. By (1.8) these numbers
are those of the particle, `IsRunningDiffusivity` and `IsRunningStrength` in
`PlanarDrift/Statements/Main.lean` (`u.model.particle.running`). -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PlanarDrift

/-- The coupling `g_r = (g₀⁻¹ + log r)⁻¹` with `g₀ = η²Q/(4π)` for `r ≥ 1`, and `g_r = g₀` for
`r < 1`, (1.7), §1.4. -/
noncomputable def coupling (η Q r : ℝ) : ℝ :=
  idealCoupling (η ^ 2 * Q / (4 * Real.pi)) (max 1 r)

/-- The running diffusivity `ā_r`, (1.9), §1.4:
`4 r² ā_r = 𝔼 ∫_{[0,1)²} 𝐄ˣ[|X_{T_r} - x|²] dx`. The integral is finite. -/
noncomputable def runningDiffusivity (μ : Measure Drift) (η r : ℝ) : ℝ :=
  (∫⁻ b : Drift, (∫⁻ x in unitCell, ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x)) ∂μ).toReal /
    (4 * r ^ 2)

/-- The running strength `Q_r`, (1.10), §1.4. The integral converges absolutely
(`CovIntegrable`), and the matrix is `Q_r I`; here `Q_r` is its first entry. -/
noncomputable def runningStrength (μ : Measure Drift) (η r : ℝ) : ℝ :=
  covIntegral μ (fun b : Drift => resolventMean η b r b) 0 0

/-- The running coupling `ĝ_r = η² Q_r / (4π ā_r²)`, §1.4. -/
noncomputable def runningCoupling (μ : Measure Drift) (η r : ℝ) : ℝ :=
  η ^ 2 * runningStrength μ η r / (4 * Real.pi * runningDiffusivity μ η r ^ 2)

end PlanarDrift
