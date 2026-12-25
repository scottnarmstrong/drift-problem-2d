module

public import PlanarDrift.Defs.Induction

/-! Proposition 4.11, the excess at the next scale (§4.5), and Theorem 4.1 (§4.1).

**Constants** (`docs/constants.md`): `C`, `c`, `P₀` depend on the law only; then `C_*`, `P`; then
`η₀`, which depends on all of them; then `η`, `R`, `r`, the square, `T`. "If `P` is large" and "if
`η` is small", which the printed statements leave to the convention of §4.1, are written out.
`μ` is the law of the drift on the space of drifts. The probabilities are outer measures; the events
are measurable by `u.GAUGE.measurable`, and nothing depends on it. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- **Proposition 4.11**, §4.5; proof §12.6. Assume `𝒮(R)` with `R ≥ η^{-2/5}`. For `R ≤ r ≤ 2R`,
every square of side `r` and every `T ≥ 0`,
`ℙ[ℰ_r(□) > C(1+T) g_r^{1/2}] ≤ C e^{-cT²} + 2 g_r^{P+1}`.

Assembly: `Excess.NextScale.proof_of`, from `Excess.Goal` and p.residual. -/
def Excess.NextScale.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C c P₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ P₀ ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, η ^ (-(2 / 5) : ℝ) ≤ R →
        Induction μ Q η Cst P R → ∀ r ∈ Icc R (2 * R), ∀ (x : Plane) (T : ℝ), 0 ≤ T →
          μ {b | ENNReal.ofReal (C * (1 + T) * √(coupling η Q r)) < gaugeExcess μ η r x r b} ≤
            ENNReal.ofReal (C * Real.exp (-(c * T ^ 2)) + 2 * coupling η Q r ^ (P + 1))

/-- (12.1), §12, proof §12.6 (`u.s12.goal`): outside an event of probability at
most `g_r^{P+1}`, `ℰ_r(□) ≤ C (g_r^{1/2} + ‖r𝐞_r‖)` with the normalized norm of `C^{.99}(□)`. The
exceptional event depends on the square. -/
def Excess.Goal.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C P₀ : ℝ, 0 < C ∧ 1 ≤ P₀ ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, η ^ (-(2 / 5) : ℝ) ≤ R →
        Induction μ Q η Cst P R → ∀ r ∈ Icc R (2 * R), ∀ x : Plane,
          μ {b | ENNReal.ofReal (C * √(coupling η Q r)) + ENNReal.ofReal C * residualNorm η r x b <
              gaugeExcess μ η r x r b} ≤ ENNReal.ofReal (coupling η Q r ^ (P + 1))

/-- **Theorem 4.1**, §4.1; proof §4.6. `C_*` and `P₀` depend on the law, `η₀` also on `P`.

Assembly: `InductionTheorem.proof_of`, from Proposition 4.2, Proposition 4.9 with the order `4`,
Proposition 4.10 and
`Excess.NextScale`. -/
def InductionTheorem.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ Cst P₀ : ℝ, 1 ≤ Cst ∧ 1 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R

end PlanarDrift
