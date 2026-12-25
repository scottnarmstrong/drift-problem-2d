module

public import PlanarDrift.Defs.Gauge
public import PlanarDrift.Defs.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! Background, node `b.resolventunique` (§11.1): the operators `1-σΔ` and
`𝓑 φ = φ - Δφ - (σ-1) ∇∇·φ` have no kernel among the functions of small exponential growth. -/

@[expose] public section

open MeasureTheory Set
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

/-- `b.resolventunique` for `1-σΔ`. A solution in the sense of distributions which grows at most
like `e^{|x|/(4√σ)}` vanishes. (The function `e^{x₁/√σ}` is a solution.) Proof: test with the
convolution of `σ⁻¹ yukawa σ⁻¹` and a test function, cut off at a large radius; the kernel decays
like `e^{-|x|/(2√σ)}`, `Bg.YukawaDeriv`. -/
def Bg.ResolventUnique.Stmt : Prop :=
  ∀ (σ B : ℝ) (u : Plane → ℝ), 0 < σ → AEStronglyMeasurable u volume →
    (∀ᵐ x, |u x| ≤ B * Real.exp (‖x‖ / (4 * √σ))) →
    (∀ φ, IsTest univ φ → ∫ x, u x * (φ x - σ * Δ φ x) = 0) → u =ᵐ[volume] 0

/-- `b.resolventunique` for the operator `𝓑` of §11.1, which is symmetric. Proof: mollify `u`. Then
`∇·u` solves `(1-σΔ)w = 0` and `curl u` solves `(1-Δ)w = 0`, so both vanish by
`Bg.ResolventUnique`, hence `Δu = 0` and `u = 0`. -/
def Bg.ResolventUniqueField.Stmt : Prop :=
  ∀ (σ B : ℝ) (u : Plane → Plane), 1 / 2 ≤ σ → σ ≤ 2 → AEStronglyMeasurable u volume →
    (∀ᵐ x, ‖u x‖ ≤ B * Real.exp (‖x‖ / 8)) →
    (∀ φ : Plane → Plane, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, ⟪u x, φ x - Δ φ x - (σ - 1) • ∇ (divergence φ) x⟫ = 0) → u =ᵐ[volume] 0

end PlanarDrift
