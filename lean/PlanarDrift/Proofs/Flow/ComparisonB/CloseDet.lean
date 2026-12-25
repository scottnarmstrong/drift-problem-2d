module

public import PlanarDrift.Statements.Flow.Comparison

/-! The deterministic part of `Flow.Close.Stmt`, §7.7, as a statement: one realization of the
drift, for which all cells at a distance at most `4/g` are good and the displacements are at most
`g⁻⁸` there. `Flow.Close.Stmt` follows from it with `Flow.Moments.Stmt`, Markov's inequality and
`Flow.Modified.Stmt` (i). -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowClose

/-- The estimate for one realization. -/
def CloseDet : Prop :=
  ∃ κ : ℝ, ∀ ω : Plane → ℝ, IsWindow ω → ∀ L : ℕ, ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (a g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace),
    0 ≤ a → g ≤ g₀ → IsRange L g σ K ℓ A → κ * Real.log g⁻¹ ≤ ℓ → IsFreeBond σ K ℓ R →
    IsCorrection ℓ A D →
    (∀ b : Drift, IsGoodCells a b σ (g ^ (49 / 100 : ℝ)) 0 ℓ → ∀ h,
      (D b h).fn =ᵐ[volume] localDifference ω ℓ a σ b h.fn) →
    ∀ b : Drift, (∀ z : Fin 2 → ℤ, ‖latticePoint z‖ ≤ 4 * g⁻¹ →
      IsGoodCell a b σ (g ^ (49 / 100 : ℝ)) (latticePoint z)) →
    (∀ i : Fin 2, (∀ x : Plane, ‖x‖ ≤ 4 * g⁻¹ →
        |resolventMean a b K (fun y => y i) x - x i| ≤ g⁻¹ ^ 8) →
      ∫⁻ x in openSquare 0 1,
        ‖resolventMean a b K (fun y => y i) x - x i - (linearField K R D i b 0).fn x‖ₑ ^ 2 ≤
      ENNReal.ofReal (g ^ 42)) ∧
    ((∀ x : Plane, ‖x‖ ≤ 4 * g⁻¹ →
        |resolventMean a b K (fun y => ‖y‖ ^ 2) x - ‖x‖ ^ 2 - 4 * σ * K ^ 2| ≤ g⁻¹ ^ 8) →
      ∫⁻ x in openSquare 0 1,
        ‖resolventMean a b K (fun y => ‖y‖ ^ 2) x - ‖x‖ ^ 2 - 4 * σ * K ^ 2 -
          (squareField K R D b 0).fn x‖ₑ ^ 2 ≤
      ENNReal.ofReal (g ^ 42))

end PlanarDrift.FlowClose
