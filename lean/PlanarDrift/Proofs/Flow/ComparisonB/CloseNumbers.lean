module

public import PlanarDrift.Defs.Flow

/-! The numbers in the proof of `FlowClose.CloseDet`, §7.7, as a statement: for small `g` all
constants and all powers of the side `ℓ` are at most `g⁻¹`, and the two exponentials are at most
`g⁵⁰`. -/

@[expose] public section

namespace PlanarDrift.FlowClose

/-- The parameters for small `g`. -/
def CloseNumbers : Prop :=
  ∀ (c δ X C₀ : ℝ) (n L N : ℕ), 0 < c → 0 < δ → ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ),
    g ≤ g₀ → IsRange L g σ K ℓ A → 50 / c * Real.log g⁻¹ ≤ ℓ →
    X ≤ g⁻¹ ∧ C₀ ≤ g⁻¹ ∧ logs N g ≤ g⁻¹ ∧ (ℓ : ℝ) ^ n ≤ g⁻¹ ∧ 4 * (ℓ : ℝ) ≤ g⁻¹ ∧
    K + ℓ ≤ g⁻¹ ∧ g ^ (49 / 100 : ℝ) ≤ δ ∧ (ℓ : ℝ) ^ n * g ^ (49 / 100 : ℝ) ≤ 1 ∧ A ≤ 1 ∧
    Real.exp (-(g⁻¹ / 2 / (80 * (K + ℓ)))) ≤ g ^ 50 ∧ Real.exp (-(c * ℓ)) ≤ g ^ 50

end PlanarDrift.FlowClose
