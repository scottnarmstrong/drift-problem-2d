module

public import PlanarDrift.Defs.Shell
public import Mathlib.Probability.Moments.Variance

/-! Subsection 9.1, one octave (§9.1): Lemma 9.1, and Lemma 9.2 with the
localization (9.7) and the covariance of the divergence of the residual, (9.8).

The scales are those of `IsOctave`, (9.3). The constants `C`, `c` and `P₀` depend on the law
only. -/

@[expose] public section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- Lemma 9.1, Lemma "One octave", §9.1: with probability at least `1 - g_ℓ^{P-1}`,
for all `|a - a₀| ≤ s` and all positive solutions `w` in `B_d(a₀)`, `d = 64 g_ℓ^{-1/6} s`, the
logarithm of the ratio of the averages of `w` with the weights `ψ_s(· - a)` and `ψ_{2s}(· - a)` is
`Z_s(a)` up to `g_ℓ^{13/25}`, and `|Z_s(a)| ≤ g_ℓ^{2/5}`. The outer measure of the exceptional set
is bounded.

Proof: §9.1. Inputs: `Density.GoodScale.Stmt` with `(a, κ) = (1/20, 11/25)` and
`(1/6 + 1/20, 1/4)`, Proposition 8.11, (3.8) (`Good.GaugeAdjoint.Stmt`), (3.3),
`Density.Ring.Stmt`, `Flow.Running.Stmt`. The proof is deterministic outside the event that one of
two squares is not good. -/
def Density.LogOctave.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, UnderInduction μ Q P₀ fun _ P η R => ∀ ℓ K s : ℝ, IsOctave η Q R ℓ K s →
      ∀ a₀ : Plane,
        μ {b : Drift | ¬∀ a ∈ closedBall a₀ s,
            |octaveTerm μ η ℓ s a b| ≤ coupling η Q ℓ ^ (2 / 5 : ℝ) ∧
            ∀ w ∈ posSols η b (ball a₀ (64 * coupling η Q ℓ ^ (-(1 / 6) : ℝ) * s)),
              |Real.log ((∫ x, ringDensity s (x - a) * w x) /
                  ∫ x, ringDensity (2 * s) (x - a) * w x) - octaveTerm μ η ℓ s a b| ≤
                coupling η Q ℓ ^ (13 / 25 : ℝ)} ≤
          ENNReal.ofReal (coupling η Q ℓ ^ (P - 1))

/-- `u.s910.kill`, (9.7), §9.1, with `f⁽ⁿ⁾ = localIncrement η b ℓ n f`. (i) For smooth
`f` with compact support and `|f| ≤ 1`, the norm in `L²(μ)` of `∫ (∇·𝐞_ℓ) f - ℓ⁻² ∫ f⁽ⁿ⁾` is at most
`C ℓ⁻² ∫ exp(-c max(n, dist(x, supp ∇f)/ℓ)) dx`; the divergence is written as a gradient on `f`.
(ii) `∫ f⁽ⁿ⁾` is determined by the drift in an open set `U` which contains each of the squares
`□_{(2n+1)ℓ}` with centres in the grid that meets the support of `∇f`.

Proof: `∫ (∇·𝐞_ℓ) f = ℓ⁻² ∫ (𝖯_ℓ f - f)`, (9.6), which is `Gauge.Duality` and
(3.3). `𝖯_ℓ f(x) - f(x) - f⁽ⁿ⁾(x)` is the integral of `f - f(x)` against `P_ℓ - P_ℓ^D`; it
is at most twice the probability to leave the disk of radius `max(nℓ, dist(x, supp ∇f))`: outside of
`D` by the choice of `D`, and in the disk of radius `dist(x, supp ∇f)` because `f = f(x)` there.
`Flow.Displacement.Stmt` and Minkowski's inequality. (ii) `Killed.Local.Stmt`; `f` is constant in a
square which does not meet the support of `∇f`. -/
def Density.Kill.Stmt : Prop :=
  (∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C c P₀ : ℝ, 0 < c ∧ UnderInduction μ Q P₀ fun _ _ η R =>
      ∀ ℓ ∈ Icc 1 (2 * R), ∀ n : ℝ, 1 ≤ n → ∀ f, IsTest univ f → (∀ x, |f x| ≤ 1) →
        eLpNorm (fun b : Drift => -(∫ x, ⟪residual η b ℓ x, ∇ f x⟫) -
            (ℓ ^ 2)⁻¹ * ∫ x, localIncrement η b ℓ n f x) 2 μ ≤
          ENNReal.ofReal (C * (ℓ ^ 2)⁻¹) *
            ∫⁻ x, ENNReal.ofReal (Real.exp (-(c * max n (infDist x (tsupport (∇ f)) / ℓ))))) ∧
  ∀ (η ℓ n : ℝ) (f : Plane → ℝ) (U : Set Plane), 0 < ℓ → 1 ≤ n → IsTest univ f → IsOpen U →
    (∀ x, (openSquare (cellCentre ℓ x) ((2 * n + 1) * ℓ) ∩ tsupport (∇ f)).Nonempty →
      openSquare (cellCentre ℓ x) ((2 * n + 1) * ℓ) ⊆ U) →
    Measurable[Drift.sigma U] fun b : Drift => ∫ x, localIncrement η b ℓ n f x

/-- `u.s910.spectrum`, the moments (9.8), §9.1, as an expansion of a Fourier transform, with `γ =
smearedCov μ η ℓ`: the function `γ` is
even, `|z|⁴ |γ(z)|` is integrable, and `|γ̂(ξ) - η² Q_ℓ |ξ|²| ≤ C C_* g_ℓ (log g_ℓ⁻¹)⁶ ℓ² |ξ|⁴`.
Since `γ` is even, `γ̂` is the integral with the cosine.

Proof: the expansion of the cosine, with the moments of `γ` of the orders zero, two and four.
The first two follow from `Covariance.Stmt` by integration by parts. The fourth moment of `γ`:
clause (R) for `|z| ≤ C ℓ log g⁻¹`, and `Density.Kill.Stmt` for `ψ_ℓ(y - ·)` with `n` of the order
`|z|/ℓ` and independence for larger `|z|`. -/
def Density.Spectrum.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C P₀ : ℝ, UnderInduction μ Q P₀ fun Cst _ η R => ∀ ℓ ∈ Icc 1 R,
      (∀ z, smearedCov μ η ℓ (-z) = smearedCov μ η ℓ z) ∧
      Integrable (fun z => (1 + ‖z‖ ^ 4) * smearedCov μ η ℓ z) ∧
      ∀ ξ : Plane, |(∫ z, Real.cos ⟪ξ, z⟫ * smearedCov μ η ℓ z) -
          η ^ 2 * runningStrength μ η ℓ * ‖ξ‖ ^ 2| ≤
        C * Cst * coupling η Q ℓ * Real.log (coupling η Q ℓ)⁻¹ ^ 6 * ℓ ^ 2 * ‖ξ‖ ^ 4

/-- Lemma 9.2, the variance, §9.1: `Z_s(a)` is in `L²`, its mean is at most one
in absolute value (§9.3), and `Var Z_s(a) ≤ C g_ℓ`, for every `a`.

Proof: Step 3, §9.1, in physical space (difference V27): the average of the variance over a unit
cell is expanded with the second and third moments of `γ` (the paper uses the fourth); `η² Q_ℓ = 4π
ā_ℓ² ĝ_ℓ ≤ C g_ℓ` by
`Flow.Running.Stmt`; and clause (R) removes the two averages. `Density.Spectrum.Stmt` is not used.
-/
def Density.OctaveVariance.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C P₀ : ℝ, UnderInduction μ Q P₀ fun _ _ η R => ∀ ℓ K s : ℝ, IsOctave η Q R ℓ K s →
      ∀ a : Plane, MemLp (octaveTerm μ η ℓ s a) 2 μ ∧ |∫ b, octaveTerm μ η ℓ s a b ∂μ| ≤ 1 ∧
        Var[octaveTerm μ η ℓ s a; μ] ≤ C * coupling η Q ℓ

/-- Lemma 9.2, the localized variable, §9.1: for every `a` there is a variable
`Z'` which is determined by the drift in `{s/4 < |x - a| < 3s}`, with `𝔼[|Z_s(a) - Z'|²] ≤ g_ℓ⁶`.

Proof: Step 1, §9.1, `Z' = ā_ℓ⁻¹ ℓ⁻² ∫ f⁽ⁿ⁾` with `f = ringPotential s (· - a)` and `n` a
multiple of `log g_ℓ⁻¹`, by `Density.Kill.Stmt`; `n ℓ` is much smaller than `s = K ℓ`. -/
def Density.OctaveLocal.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, UnderInduction μ Q P₀ fun _ _ η R => ∀ ℓ K s : ℝ, IsOctave η Q R ℓ K s →
      ∀ a : Plane, ∃ Z' : Drift → ℝ, Measurable[Drift.sigma (annulus a (s / 4) (3 * s))] Z' ∧
        ∫⁻ b, ENNReal.ofReal ((octaveTerm μ η ℓ s a b - Z' b) ^ 2) ∂μ ≤
          ENNReal.ofReal (coupling η Q ℓ ^ 6)

end PlanarDrift
