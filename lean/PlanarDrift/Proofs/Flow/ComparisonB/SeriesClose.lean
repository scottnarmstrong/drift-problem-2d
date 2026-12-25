module

public import PlanarDrift.Proofs.Flow.Series.Core

/-! The summation in the proof of `Flow.Close.Stmt`, §7.7, as a statement: a bounded solution
of the equation of the series with the additional sources `f z` differs from the series by a small
amount at `0`, if the `f z` are small for `|z| ≤ r` and grow at most linearly. -/

@[expose] public section

namespace PlanarDrift.FlowClose

/-- The summation over the sources. -/
def SeriesClose : Prop :=
  ∀ (ℓ : ℕ) (γ B A M C₀ c c' P e r : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace) (q f : (Fin 2 → ℤ) → SourceSpace)
    (w : (Fin 2 → ℤ) → LocalSpace ℓ),
    FlowSeries.Small γ B A M C₀ R D → 0 ≤ c → 0 ≤ c' → 0 ≤ P → 0 ≤ e →
    (∀ z, ‖q z‖ ≤ c * (1 + ‖latticePoint z‖)) → (∀ z, ‖w z‖ ≤ c') →
    (∀ z, ‖f z‖ ≤ P * (1 + ‖latticePoint z‖)) → (∀ z, ‖latticePoint z‖ ≤ r → ‖f z‖ ≤ e) →
    (∀ z, HasSum (fun z' => R (z - z') (q z' + f z' + γ • D z' (w z'))) (w z)) →
    ‖w 0 - seriesSum γ R D q 0‖ ≤
      2 * B * (C₀ * M ^ 2 * e + 160 * C₀ * M ^ 3 * P * Real.exp (-(r / (80 * M))))

end PlanarDrift.FlowClose
