module

public import PlanarDrift.Defs.Density

/-! The results of Sections 9 and 10 which other parts use: Proposition 4.8 (§4.4, proof
§9.3), Proposition 4.9 (§4.4, proof §10.4) and Corollary 10.5
(§10.4, proof §10.4). Later sections use Proposition 4.9 and Corollary 10.5 only.

**Constants.** `B` and `P₀` depend on the order `p` (and on `ε`) and on the law, and not on `C_*` or
`P`; they come first. `η₀` depends on `p`, `P`, `C_*` and the law. Nothing depends on `R`, `r`, the
square or the point.

**Measurability** (rule M). The moments are integrals `∫⁻` of nonnegative functions of the drift.
`H_r(x, y)` is measurable in the drift by `Density.HarnackRatio.Stmt`
(`Statements/Density/Suprema.lean`); the density, the stream function and the residual at a point
are continuous in the drift (`u.model.cont`), and the Hölder norm is measurable
(`u.GAUGE.measurable`). The random variable `Y` of the corollary is measurable by assertion. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- Proposition 4.8, Proposition "Oscillation of the density", §4.4: for `1 ≤ p ≤ p₀`,
`0 < r ≤ max(η⁻¹, g_R⁵ R)` and `|x - y| ≤ r`, `𝔼[H_r(x,y)^p] ≤ C g_r^{-Cp²}`. The constant `C`
depends on the law only, `P₀` also on `p₀`. The supremum `H_r` is finite, at least one, measurable
and an upper bound for the ratios of every solution by `Density.HarnackRatio.Stmt`.

Proof: `Proofs/Density/AssemblyDensity.lean`, from `Density.Center.Stmt`, `Density.Neighbors.Stmt`,
`Density.RingShift.Stmt`, `Density.RingSup.Stmt`, `Density.SolutionRules.Stmt`,
`Density.SmallHarnack.Stmt`, `Density.HarnackRatio.Stmt` and `Bg.ExpHolder.Stmt`. -/
def Density.Oscillation.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C : ℝ, ∀ p₀ : ℝ, 1 ≤ p₀ → ∃ P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R →
        ∀ p ∈ Icc 1 p₀, ∀ r : ℝ, 0 < r → r ≤ max η⁻¹ (coupling η Q R ^ 5 * R) →
        ∀ x y : Plane, dist x y ≤ r →
          ∫⁻ b : Drift, ENNReal.ofReal (harnackRatio η b r x y ^ p) ∂μ ≤
            ENNReal.ofReal (C * coupling η Q r ^ (-(C * p ^ 2)))

/-- Proposition 4.9, Proposition "Moments", §4.4: for every `1 ≤ r ≤ 2R`, every point `x` and
every square of side `r`, here with the centre `z`,
`𝔼[ρ_r(x)^p + ρ_r(x)^{-p} + |k_r(x)|^p + ‖r 𝐞_r‖^p] ≤ g_r^{-B}`, with the normalized norm of
`C^{.99}`. Each of the four terms is nonnegative, so each has this bound. The density is positive at
every point (`x.model.density`), so the negative power is the paper's.

Proof: `Proofs/Density/AssemblyMoments.lean`, from `Density.PointUpper.Stmt`,
`Density.PointLower.Stmt`, `Density.PointGauge.Stmt` and `Density.ResidualHolder.Stmt`. -/
def Density.Moments.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ p : ℝ, 1 ≤ p → ∃ B P₀ : ℝ, 0 < B ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R →
        ∀ r ∈ Icc 1 (2 * R), ∀ x z : Plane,
          ∫⁻ b : Drift, (ENNReal.ofReal (density η b r x ^ p) +
              ENNReal.ofReal (density η b r x ^ (-p)) + ENNReal.ofReal (|stream η b r x| ^ p) +
              residualNorm η r z b ^ p) ∂μ ≤
            ENNReal.ofReal (coupling η Q r ^ (-B))

/-- Corollary 10.5, Corollary "All subsquares", §10.4: for every `1 ≤ r ≤ 2R` and every square
`V`, here with the centre `x` and the side `S`, there is one random variable `Y` with
`𝔼[Y^p] ≤ g_r^{-B}` such that, for every realization, every `0 < h ≤ 1` and every subsquare `□` of
side `hS`, the number `h^{-ε} Y` bounds the matrix `𝐀(□; 𝐚_r)`, here through its quadratic form
(3.9), and the normalized norm of `ρ_r + ρ_r⁻¹ + |k_r| + |r 𝐞_r|` in `L⁴(□)`. The paper has the sum
of the two; the factor two is absorbed by `Y`. `Y` depends on `V`, `r`, `p`, `ε`, and not on `h` or
`□`.

Proof: `Proofs/Density/AssemblySquares.lean`, §10.4, from `Density.Moments.Stmt` with the order
`M = 3 max(p, 2, 2/ε)`, `Model.Continuous.Stmt` and `Gauge.Density.Stmt`. `Y` is `‖Φ‖³` with the
norm of `L^M(V)`; it is finite for each realization, since the gauge is bounded
(`x.model.gauge`), and measurable since the gauge is jointly measurable in the drift and the point.
The matrix is bounded with constant competitors in (3.9). -/
def Density.Squares.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ p ε : ℝ, 1 ≤ p → 0 < ε → ∃ B P₀ : ℝ, 0 < B ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R →
        ∀ r ∈ Icc 1 (2 * R), ∀ (x : Plane) (S : ℝ), 0 < S →
          ∃ Y : Drift → ℝ, Measurable Y ∧ (∀ b, 0 ≤ Y b) ∧
            ∫⁻ b, ENNReal.ofReal (Y b ^ p) ∂μ ≤ ENNReal.ofReal (coupling η Q r ^ (-B)) ∧
            ∀ (b : Drift), ∀ h ∈ Ioc (0 : ℝ) 1, ∀ z : Plane,
              openSquare z (h * S) ⊆ openSquare x S →
              (∀ q q' : Plane,
                coarseForm (openSquare z (h * S)) (density η b r) (stream η b r) q q' ≤
                  h ^ (-ε) * Y b * (‖q‖ ^ 2 + ‖q'‖ ^ 2)) ∧
              avgNorm 4 z (h * S) (fun y => density η b r y + (density η b r y)⁻¹ +
                |stream η b r y| + ‖r • residual η b r y‖) ≤ ENNReal.ofReal (h ^ (-ε) * Y b)

end PlanarDrift
