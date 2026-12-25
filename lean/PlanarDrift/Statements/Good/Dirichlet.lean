module

public import PlanarDrift.Defs.Gauged
public import PlanarDrift.Defs.Induction
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Proposition 4.6 "Dirichlet problem" (§4.3, proof §8.2) in Lipschitz domains,
with the norm of `L²(U)` on the left in place of `H^{3/4}(U)` (`docs/differences.md`, V5; Theorem A
uses the norm of `L²` only). Lemma 8.5 for Lipschitz domains is not stated separately:
its only other uses are in squares, `Good.DirichletSquare`, and Proposition 8.8,
`Good.DirichletGauged`.

**Proof.** No fractional norms in `U`. Let `φ = u - ū` and let `ψ ∈ H¹₀(U)` solve `-Δψ = φ`. Then
`σ∫φ² = ∫(σ-𝐚)∇u·∇ψ - ∫(𝐞·∇u)ψ + ∫(ρ-1)fψ`. The first two integrals are sums over Whitney squares of
products of the local norms `N_{1/10}` and `P_{1/10}` (`Good.WhitneyLocal`, `Good.WhitneyPairing`);
the loss of a power of the side is paid by the weighted bound `Bg.LipLayer` for `∇ψ`. The third one
is `-r²∫𝐞·∇(fψ)`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-- Proposition 4.6, §4.3, with the norm of `L²(U)`. `U` is a Lipschitz domain in the unit square
with centre `0`; `δ₀` and `C` depend on `U` only. If the square with centre `0` and side `r` is
`δ`-good at the length `r`, then the solutions of `-Δu + ηr b(r·)·∇u = f` and `-ā_r Δū = f` with the
boundary values `h` satisfy `‖u - ū‖_{L²(U)} ≤ Cδ(‖f‖_{H¹(U)} + ‖h‖_{H²(U)})`. Boundary values: `u -
h ∈ H¹₀(U)`.

Proof: `Good.DirichletGauged` with `z = 0`, `l = r`, and `Good.OfGood`. -/
def Good.Dirichlet.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → U ⊆ openSquare 0 1 → ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
    ∀ (μ : Measure Drift) (η r δ : ℝ) (b : Drift), 0 < η → 1 ≤ r →
      runningDiffusivity μ η r ∈ Icc (1 / 2 : ℝ) 2 → 0 < δ → δ ≤ δ₀ → IsGoodAt μ η r δ 0 r b →
    ∀ (f h u v : Plane → ℝ) (p ph : Plane → Plane) (H : Fin 2 → Plane → Plane),
      IsH1 U f p → IsH2 U h ph H →
      SolvesDirichlet U 1 (fun x => (η * r) • b (r • x)) f h u →
      SolvesDirichlet U (runningDiffusivity μ η r) 0 f h v →
      eLpNorm (fun x => u x - v x) 2 (volume.restrict U) ≤
        ENNReal.ofReal (C * δ) * (h1Norm U f p + h2Norm U h ph H)

/-- Proposition 4.6 in a gauged square with centre `z` and side `l`, in units of the side: the drift
in these units is `ηl b(z + l·)`. Used by Proposition 8.8 (ii), (iii) in squares of side `8s`, which
may
be shorter than `r`; "for `S⁻²τ` we argue as in the proof of Proposition 4.6, in units of
`S`", §8.3.

Proof: `Good.Dilate` to the unit square, `Good.GaugePrimal`; then as in the header, with
`Good.DirichletEnergy`, `Good.WhitneyLocal`, `Good.WhitneyPairing`, `Bg.Whitney`, `Bg.InteriorHalf`,
`Bg.LipLayer`, `Bg.LipH10Layer`. Assembled in `Proofs/Good/AssemblyDirichlet.lean`. -/
def Good.DirichletGauged.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → U ⊆ openSquare 0 1 → ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
    ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (σ r δ : ℝ) (z : Plane)
      (l : ℝ), IsGaugedSquare η b ρ k e σ r δ z l → δ ≤ δ₀ →
    ∀ (f h u v : Plane → ℝ) (p ph : Plane → Plane) (H : Fin 2 → Plane → Plane),
      IsH1 U f p → IsH2 U h ph H →
      SolvesDirichlet U 1 (fun x => (η * l) • b (z + l • x)) f h u →
      SolvesDirichlet U σ 0 f h v →
      eLpNorm (fun x => u x - v x) 2 (volume.restrict U) ≤
        ENNReal.ofReal (C * δ) * (h1Norm U f p + h2Norm U h ph H)

/-! ### Steps -/

/-- `u.s8.whitney.local`, §8.2: the bounds (8.4) in one square `W` with centre `y`
and side `ℓ`, for the equation `-∇·(𝐚∇u) + 𝐞·∇u = ρf`, in a gauged square of side one. With `M =
(∫_W ρ|∇u|²)^{1/2} + ‖f‖_{L²(W)} + ℓ‖∇f‖_{L²(W)}`, the norm of `(𝐚-σ)∇u` in `H^{-1/10}(W)` in units
of the side is at most `Cδℓ^{-1/48}M`, and those of `∇u` and `𝐚∇u` are at most `Cℓ^{-1/48}M`.
 Proof: Proposition 6.4, where the excess of `W` is at most `δℓ^{-1/96}`; two such factors occur.
 The norm
of the right side `ρf - 𝐞·∇u` in `H^{-9/10}(W)`: `Good.ResidualNorms` with `‖𝐞‖ ≤ δ` in `W`, which
has a factor `ℓδ`, and `Good.DensityNorm` with `Good.Smaller`. -/
def Good.WhitneyLocal.Stmt : Prop :=
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane)
    (σ r δ : ℝ), IsGaugedSquare η b ρ k e σ r δ 0 1 → δ ≤ δ₀ → ∀ (y : Plane) (ℓ : ℝ), 0 < ℓ →
    openSquare y ℓ ⊆ openSquare 0 1 → ∀ (u f : Plane → ℝ) (p q : Plane → Plane) (M : ℝ),
      IsH1 (openSquare y ℓ) u p → IsH1 (openSquare y ℓ) f q →
      IsGaugedSol (openSquare y ℓ) ρ k e 0 (fun x => ρ x * f x) p →
      M = energyNorm (openSquare y ℓ) ρ p + √(∫ x in openSquare y ℓ, f x ^ 2) +
        ℓ * √(∫ x in openSquare y ℓ, ‖q x‖ ^ 2) →
      ENNReal.ofReal ℓ * negNorm (1 / 10) y ℓ (fun x => flux ρ k p x - σ • p x) ≤
          ENNReal.ofReal (C * δ * ℓ ^ (-(1 / 48) : ℝ) * M) ∧
        ENNReal.ofReal ℓ * (negNorm (1 / 10) y ℓ p + negNorm (1 / 10) y ℓ (flux ρ k p)) ≤
          ENNReal.ofReal (C * ℓ ^ (-(1 / 48) : ℝ) * M)

/-- `u.s8.whitney.local`, the sum over the squares, §8.2: if in each Whitney square `W`
of side `ℓ` the norm of `G` in `H^{-1/10}` is at most `ℓ^{-1/48}(∫_{2W} α²)^{1/2}` and that of `Ψ`
in `H^{1/10}` at most `(∫_{2W} β²)^{1/2}`, both in units of the side, then `|∫_U G·Ψ| ≤ C (∫_U
α²)^{1/2} (∫_U β² dist^{-1/24})^{1/2}`, with a universal `C`. Any bounded open set.

Proof: `Bg.Whitney`; `|∫_W G·Ψ| ≤ ℓ² N P`; the inequality of Cauchy–Schwarz. -/
def Good.WhitneyPairing.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ U : Set Plane, IsOpen U → Bornology.IsBounded U →
    ∀ (G Ψ : Plane → Plane) (α β : Plane → ℝ≥0∞), MemLp G 2 (volume.restrict U) →
      MemLp Ψ 2 (volume.restrict U) → AEMeasurable α (volume.restrict U) →
      AEMeasurable β (volume.restrict U) →
      (∀ (y : Plane) (ℓ : ℝ), 0 < ℓ → openSquare y (4 * ℓ) ⊆ U →
        (∀ x ∈ openSquare y (2 * ℓ), ℓ ≤ Metric.infDist x Uᶜ ∧ Metric.infDist x Uᶜ ≤ 8 * ℓ) →
        ENNReal.ofReal ℓ * negNorm (1 / 10) y ℓ G ≤ ENNReal.ofReal (ℓ ^ (-(1 / 48) : ℝ)) *
            (∫⁻ x in openSquare y (2 * ℓ), α x ^ 2) ^ (1 / 2 : ℝ) ∧
          ENNReal.ofReal ℓ * posNorm (1 / 10) y ℓ Ψ ≤
            (∫⁻ x in openSquare y (2 * ℓ), β x ^ 2) ^ (1 / 2 : ℝ)) →
      ENNReal.ofReal |∫ x in U, ⟪G x, Ψ x⟫| ≤ ENNReal.ofReal C *
        (∫⁻ x in U, α x ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ x in U, β x ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ))) ^ (1 / 2 : ℝ)

/-- `u.s8.whitney.energy`, Step 2, §8.2: the energy `∫_U ρ|∇u|²` of the solution in units of
the side is bounded by the data. `U` is a Lipschitz domain in the unit square, and the gauged square
has side one.
 Proof: test the equation with `u - h`. The terms `∫𝐚∇u·∇h` and `∫(𝐞·∇u)(u-h)` are sums over Whitney
squares (`Good.WhitneyLocal`, `Good.WhitneyPairing`), with `Bg.LipH1Layer` for `∇h` and `f` and
`Bg.LipH10Layer` for `u - h` (or `Bg.LipLayer` for both); `∫(ρ-1)f(u-h) = -r²∫𝐞·∇(f(u-h))`. For
small `δ₀` the energy is absorbed. The dual problem is treated in the same way. -/
def Good.DirichletEnergy.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → U ⊆ openSquare 0 1 → ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
    ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (σ r δ : ℝ),
      IsGaugedSquare η b ρ k e σ r δ 0 1 → δ ≤ δ₀ →
    ∀ (f h u : Plane → ℝ) (p ph pu pw : Plane → Plane) (H : Fin 2 → Plane → Plane),
      IsH1 U f p → IsH2 U h ph H → IsH1 U u pu → IsH10 U (fun x => u x - h x) pw →
      IsGaugedSol U ρ k e 0 (fun x => ρ x * f x) pu →
      ENNReal.ofReal (energyNorm U ρ pu) ≤
        ENNReal.ofReal C * (h1Norm U f p + h2Norm U h ph H)

end PlanarDrift
