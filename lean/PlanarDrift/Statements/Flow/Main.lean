module

public import PlanarDrift.Defs.Induction

/-! The two results of Section 7 which the later parts use: Proposition 4.5 (§4.2,
proof §7.8) and Proposition 4.3 (§4.2, proof §7.8).

**Constants.** `C`, `c` and `P₀` depend on the law only, not on `C_*` or `P`; `η₀` depends on
`C_*`, `P` and the law. This is the order of `docs/constants.md` and of §4.1. Nothing depends
on `R`, on the lengths, on the square or on the point.

**Objects.** The numbers `ā_r`, `Q_r`, `ĝ_r` of `Defs/Running.lean` are those of the paper if the
integral of the covariances converges absolutely; this is a part of the conclusion (rule J). The
particle is replaced by the resolvent (difference V3): `𝐏ʸ[max_{t ≤ T_r} |X_t - y| ≥ nr]` is
`exitProb (Metric.ball y (n r)) η b r y`, one minus the mass of the resolvent of the ball. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- Proposition 4.5, Proposition "Displacement", §4.2: under `𝒮(R)`, for `1 ≤ r ≤ 2R`, every
real `n ≥ 1` and every square of side `r`, here with the centre `x`,
`𝔼[sup_{y ∈ □} 𝐏ʸ[max_{0≤t≤T_r} |X_t - y| ≥ nr]] ≤ C e^{-cn}`.

The bound is stated for a measurable majorant `F` of the supremum (rule M), which is at most one, so
the same bound holds for all moments of the supremum. By monotonicity in the open set
(`u.model.killed.order`) it holds for `exitProb U η b r y` with any open `U ⊇ B(y, nr)`, for example
for the fixed square with centre `x` and side `(2n+1)r`, for all `y ∈ □`.

Proof: §7.8, from `Flow.Escape.Stmt` (Lemma 7.3) with `s = min r R`,
`Flow.Running.Stmt` (`ā_s ∈ [1/2, 2]`) and the clauses of `𝒮(R)` at the length `s`. Assembly:
`Proofs/Flow/AssemblyDisplacement.lean`. -/
def Flow.Displacement.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C c P₀ : ℝ, 0 < c ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R →
        ∀ r ∈ Icc 1 (2 * R), ∀ n : ℝ, 1 ≤ n → ∀ x : Plane,
          ∃ F : Drift → ℝ≥0∞, Measurable F ∧ (∀ b, F b ≤ 1) ∧
            (∀ b : Drift, ∀ y ∈ openSquare x r,
              ENNReal.ofReal (exitProb (Metric.ball y (n * r)) η b r y) ≤ F b) ∧
            ∫⁻ b, F b ∂μ ≤ ENNReal.ofReal (C * Real.exp (-(c * n)))

/-- Proposition 4.3, Proposition "Flow", §4.2, with (4.1) and (4.2): under
`𝒮(R)`, for `1 ≤ s ≤ r ≤ g_R^{-1/4} R`, `|1/ĝ_r - 1/g_r| ≤ C g_r^{-9/10}`, `|ā_r - ā_s| ≤ C
g_s^{3/5}` and `|ā_r - 1| ≤ C g₀^{3/5}`. Here `g₀ = coupling η Q 1`. The bounds
(4.3), §4.2, are omitted (difference V2): the later proofs use differences. The absolute
convergence in the first clause is `u.model.cov.decay`; it holds for every `r > 0`.

Proof: §7.8 with steps `r ≤ r' ≤ 2r` in place of derivatives, from `Flow.Short.Stmt` and
`Flow.Step.Stmt`. Assembly: `Proofs/Flow/AssemblyFlow.lean`. -/
def Flow.Running.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R →
        ∀ s r : ℝ, 1 ≤ s → s ≤ r → r ≤ coupling η Q R ^ (-(1 / 4) : ℝ) * R →
          CovIntegrable μ (fun b : Drift => resolventMean η b r b) ∧
          |(runningCoupling μ η r)⁻¹ - (coupling η Q r)⁻¹| ≤
            C * coupling η Q r ^ (-(9 / 10) : ℝ) ∧
          |runningDiffusivity μ η r - runningDiffusivity μ η s| ≤
            C * coupling η Q s ^ (3 / 5 : ℝ) ∧
          |runningDiffusivity μ η r - 1| ≤ C * coupling η Q 1 ^ (3 / 5 : ℝ)

end PlanarDrift
