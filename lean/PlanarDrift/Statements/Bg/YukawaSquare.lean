module

public import PlanarDrift.Defs.Resolvent
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-! Background for Proposition 7.14, Step 2, §7.10: the kernel of `(θ-Δ)⁻²` near the origin. -/

@[expose] public section

open MeasureTheory

namespace PlanarDrift

/-- The convolution of `yukawa θ` with itself is `(4πθ)⁻¹ = ∫ dp/(2π)² (θ+|p|²)⁻²` at `0`, and it
differs from this number at `z` by at most `C |z|² (1 + log⁺ (√θ|z|)⁻¹)`, uniformly in `θ`. (At
`z = 0` the logarithm is zero by convention.)

Proof: `H(z) = ∫ yukawa θ (z-y) yukawa θ y dy` is continuous, since `yukawa θ ∈ L²`, and
`H(0) = (4πθ)⁻¹` by `Bg.YukawaMass` (first clause; the kernel is even). By the resolvent identity
(second clause) `H` is `-∂_θ yukawa θ`, and by the third clause `∇H(z) = -(yukawa θ z / 2) z` for
`z ≠ 0`; the bound of `Bg.YukawaDeriv` for `yukawa θ`, integrated from `0` to `z`. Or directly:
`H = ∫₀^∞ t e^{-θt} heat t dt` by `Bg.HeatSemigroup`, and `1 - e^{-|z|²/4t} ≤ |z|²/4t ∧ 1`. -/
def Bg.YukawaSquare.Stmt : Prop :=
  ∃ C : ℝ, ∀ (θ : ℝ) (z : Plane), 0 < θ →
    Integrable (fun y => yukawa θ (z - y) * yukawa θ y) ∧
    |(∫ y, yukawa θ (z - y) * yukawa θ y) - (4 * Real.pi * θ)⁻¹| ≤
      C * ‖z‖ ^ 2 * (1 + Real.posLog (√θ * ‖z‖)⁻¹)

end PlanarDrift
