module

public import PlanarDrift.Defs.Induction

/-! The gauge of a drift: Lemma 3.1 with (3.3) and (3.4), §3.1; the averages
of the density (3.5), §3.1, and §3.4; measurability of the excess and of the
norms in the induction statement (§3.4); change of units (§5.1, §6.1).

`b` is any measurable field with `|b| ≤ 1`, in particular a drift; `η ≥ 0` and `r > 0` are
arbitrary. The bounds of `ρ_r`, `𝐞_r`, `k_r` for each drift are `Gauge.Density.Stmt`,
`Gauge.Residual.Stmt` of part Model. (3.2) and (6.1) are `Good.GaugePrimal.Stmt`,
`Good.GaugeAdjoint.Stmt`: for a bounded drift the identity (3.2) is meaningful in the weak form
only. (3.6) and (3.7), §3.2, are `Excess.GaugeQuotient.Stmt`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-- Lemma 3.1 (ii), (3.3), §3.1, proof §3.1: `r² ∇·𝐞_r = ρ_r - 1` at every point,
with a residual of class `C¹`.

Proof, as in the paper: both sides solve the same equation, and `1 - r²Δ` is cancelled. Inputs:
`Bg.YukawaConv` for `𝐞_r ∈ C¹` and `∇·𝐞_r = ∇G_r * (ηρ_r b)`. -/
def Gauge.Divergence.Stmt : Prop :=
  ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    ContDiff ℝ 1 (residual η b r) ∧
      ∀ x, r ^ 2 * divergence (residual η b r) x = density η b r x - 1

/-- (3.4), §3.1: `ηρ_r b = 𝐞_r - ∇ρ_r - J∇k_r` almost everywhere, where `∇ρ_r`, `∇k_r` are
the weak gradients. They are the same functions `Dρ`, `Dk` for all squares.

Proof: `(1-r²Δ)𝐞_r = ηρ_r b` in the sense of distributions (`Bg.YukawaConv`),
`Δ𝐞 = ∇(∇·𝐞) + J∇ curl 𝐞`, and `Gauge.Divergence`. That `ρ_r` and `k_r` are in `H¹_loc` is part of
`Gauge.Density` and `Gauge.Residual`. -/
def Gauge.Current.Stmt : Prop :=
  ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    ∃ Dρ Dk : Plane → Plane,
      (∀ (z : Plane) (l : ℝ), 0 < l → IsH1 (openSquare z l) (density η b r) Dρ ∧
        IsH1 (openSquare z l) (stream η b r) Dk) ∧
      ∀ᵐ x, (η * density η b r x) • b x = residual η b r x - Dρ x - rot (Dk x)

/-- (3.5), §3.1, and `u.GAUGE.subsquare`, §3.4. (i) In a square of side `r`
the average of `ρ_r - 1` is at most `4 sup |r𝐞_r|`. (ii) In a subsquare of side `t` the averages of
`ρ_r - 1` and of `k_r` are at most `4 (r/t)^{1/100}` times the norm of `r𝐞_r` in `C^{.99}`; for
`t = 3^{-i} r` this is the factor `3^{i/100}` of §3.4. Proof: `Gauge.Divergence` and the divergence
theorem, `Bg.DivergenceMean`, with `a = 0` and with `a` the value of `𝐞_r` at the centre. -/
def Gauge.Averages.Stmt : Prop :=
  ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → Measurable b → (∀ x, ‖b x‖ ≤ 1) → ∀ z : Plane,
    ENNReal.ofReal |⨍ x in openSquare z r, (density η b r x - 1)| ≤
      4 * ⨆ x ∈ openSquare z r, ‖r • residual η b r x‖ₑ ∧
    ∀ (y : Plane) (t : ℝ), 0 < t → openSquare y t ⊆ openSquare z r →
      ENNReal.ofReal |⨍ x in openSquare y t, (density η b r x - 1)| ≤
        ENNReal.ofReal (4 * (r / t) ^ (1 / 100 : ℝ)) *
          holderNorm (99 / 100) z r (fun x => r • residual η b r x) ∧
      ENNReal.ofReal |⨍ x in openSquare y t, stream η b r x| ≤
        ENNReal.ofReal (4 * (r / t) ^ (1 / 100 : ℝ)) *
          holderNorm (99 / 100) z r (fun x => r • residual η b r x)

/-- `u.DENS.mean`, §3.1: "by duality, the expectation of `ρ_r` has average one over a unit square".
Proof: Tonelli; the integral of `ρ_r` over `[0,1)²` is that over the starting point `x ∈ ℝ²` of the
mass of the law of `X_{T_r}` in `[0,1)²`; divide the plane into cells and use (P1),
`Resolvent.Affine`. -/
def Gauge.DensityMean.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η r : ℝ), IsDriftLaw μ Q → 0 ≤ η → 0 < r →
    ∫⁻ b : Drift, (∫⁻ x in unitCell, ENNReal.ofReal (density η b r x)) ∂μ = 1

/-- `u.GAUGE.measurable`, §3.4 (tacit in the definition of `𝒮(R)`): the Hölder norms of the
residual, the coarse-grained matrices, the defects and the excess are measurable functions of the
drift, for every length, every square and every `σ`. In particular the events in `InductionAt` and
`IsGoodAt` are measurable.

Proof: `𝐞_r(x)`, `ρ_r(x)`, `k_r(x)` are continuous in the drift for each `x` (`Model.Continuous`),
so a supremum of them is lower semicontinuous. For fixed competitors the average in (3.9) is
continuous in the drift by dominated convergence, with the bounds of `Gauge.Density` which are
uniform in the drift; so `coarseForm` is upper semicontinuous. The defect is a supremum over a
circle, which reduces to a countable dense set because the form is continuous in `(p, q)`,
`CG.Quadratic`. -/
def Gauge.NormsMeasurable.Stmt : Prop :=
  ∀ η r : ℝ, 0 ≤ η → 0 < r → ∀ (z : Plane) (l : ℝ), 0 < l →
    (∀ α : ℝ, Measurable fun b : Drift => holderNorm α z l (residual η b r)) ∧
    Measurable (residualNorm η r z) ∧
    (∀ p q : Plane, Measurable fun b : Drift =>
      coarseForm (openSquare z l) (density η b r) (stream η b r) p q) ∧
    ∀ σ : ℝ, (Measurable fun b : Drift =>
        defect (openSquare z l) (density η b r) (stream η b r) σ) ∧
      Measurable fun b : Drift => excess z l (density η b r) (stream η b r) σ

/-- `x.BC.units`, "invariance of the excess": the coarse-grained matrix, the defect and the excess
in units of a length `S` and with the origin at `a`, §6.1. The gauge in these units is
`Gauge.Affine.Stmt` of part Model. The norms are `Norms.avgNorm_eq`, `Norms.posNorm_eq`,
`Norms.negNorm_eq`, `Norms.holderNorm_eq` (proved). Proof: `Bg.H1Affine`; the competitor `φ` becomes
`S⁻¹ φ(a + S·)`, so that `∇φ` and `G` keep their values. -/
def CG.Affine.Stmt : Prop :=
  ∀ (a z : Plane) (S l σ : ℝ) (ρ k : Plane → ℝ), 0 < S → 0 < l →
    (∀ p q, coarseForm (openSquare z l) (rescale a S ρ) (rescale a S k) p q =
      coarseForm (openSquare (a + S • z) (S * l)) ρ k p q) ∧
    defect (openSquare z l) (rescale a S ρ) (rescale a S k) σ =
      defect (openSquare (a + S • z) (S * l)) ρ k σ ∧
    excess z l (rescale a S ρ) (rescale a S k) σ = excess (a + S • z) (S * l) ρ k σ

end PlanarDrift
