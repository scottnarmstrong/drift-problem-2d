module

public import PlanarDrift.Defs.FlowChain

/-! Subsection 7.4, the series for one realization (Lemma 7.7, `x.s7.modified`, (7.14), the
second half of (7.31); §§7.4–7.5, §7.7).

The spaces `𝒴_n` of §7.4 are replaced by a pointwise bound: the solution at `z` is bounded by the
sum of the norms of the sources at `z'` with the weight `e^{-|z-z'|/(20(K+ℓ))}`. It contains the
bounds in all `𝒴_n`, with the factor `Λ K²` of (7.12) from the sum over `z'`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- Lemma 7.7, Lemma "The series", §7.4, for any bond `R` with the bounds of Lemma 7.6
(i) and any operators `D z` with norm at most `A = Λε` which vanish on constants; there is no
probability. The cases are the free bond with the corrections, the mean bond with the centred
corrections, and the mean bond with the corrections cut off at a distance. Let `w = seriesSum γ R D
q`. Then all series converge, `w` solves `w = R(q + γ D w)`, it has the bounds above, and it is the
only solution for which the weighted sum of the norms is finite. The term number `m` has the
additional factor `g^{m/8}`.

Proof, §7.4: `|R D h|` loses the factor `Λ ε ∑_x (1+|x|)⁻¹ e^{-|x|/(20(K+ℓ))} ≤ Λ ε K ≤
g^{1/8}` (`Bg.LatticeSum.Stmt`, `Bg.LatticeConv.Stmt` with `c = 1/10` and `κ = 1/20`). -/
def Flow.Series.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace) (q : (Fin 2 → ℤ) → SourceSpace),
    g ≤ g₀ → IsRange L g σ K ℓ A → IsBond (logs L g) (1 / 10) (K + ℓ) R →
    (∀ z, ‖D z‖ ≤ A ∧ D z (LocalSpace.one ℓ) = 0) →
    Summable (fun z => Bg.weight 0 (1 / 20) (K + ℓ) z * ‖q z‖) →
    (∀ z, Summable (fun z' => R (z - z') (q z')) ∧
      (∀ m, Summable fun z' => R (z - z') (D z' (seriesTerm (1 - (K ^ 2)⁻¹) R D q m z'))) ∧
      Summable (fun m => seriesTerm (1 - (K ^ 2)⁻¹) R D q m z) ∧
      HasSum (fun z' => R (z - z') (q z' + (1 - (K ^ 2)⁻¹) •
          D z' (seriesSum (1 - (K ^ 2)⁻¹) R D q z')))
        (seriesSum (1 - (K ^ 2)⁻¹) R D q z) ∧
      Summable (fun z' => Bg.weight 0 (1 / 20) (K + ℓ) (z - z') * ‖q z'‖) ∧
      (∀ m, ‖seriesTerm (1 - (K ^ 2)⁻¹) R D q m z‖ ≤
        logs C g * g ^ ((m : ℝ) / 8) * ∑' z', Bg.weight 0 (1 / 20) (K + ℓ) (z - z') * ‖q z'‖) ∧
      ‖seriesSum (1 - (K ^ 2)⁻¹) R D q z‖ ≤
        logs C g * ∑' z', Bg.weight 0 (1 / 20) (K + ℓ) (z - z') * ‖q z'‖ ∧
      (seriesSum (1 - (K ^ 2)⁻¹) R D q z).osc ≤
        logs C g * ∑' z', Bg.weight 1 (1 / 20) (K + ℓ) (z - z') * ‖q z'‖) ∧
    ∀ w : (Fin 2 → ℤ) → LocalSpace ℓ, Summable (fun z => Bg.weight 0 (1 / 20) (K + ℓ) z * ‖w z‖) →
      (∀ z, HasSum (fun z' => R (z - z') (q z' + (1 - (K ^ 2)⁻¹) • D z' (w z'))) (w z)) →
      ∀ z, w z = seriesSum (1 - (K ^ 2)⁻¹) R D q z

/-- (7.12), §7.4: the expansion around the mean resolvent. With the free bond and the
operators `D z`, and with the mean bond and `D z - T`, the series have the same sum. Proof: both
solve the same equation, by the second equation of `Flow.MeanBond.Stmt`; uniqueness in
`Flow.Series.Stmt`. -/
def Flow.SeriesMean.Stmt : Prop :=
  ∀ L : ℕ, ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (T : LocalSpace ℓ →L[ℝ] SourceSpace)
    (D : (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace) (q : (Fin 2 → ℤ) → SourceSpace),
    g ≤ g₀ → IsRange L g σ K ℓ A → IsFreeBond σ K ℓ R → IsMeanCorrection ℓ A T →
    (∀ z, ‖D z‖ ≤ A ∧ D z (LocalSpace.one ℓ) = 0) →
    Summable (fun z => Bg.weight 0 (1 / 20) (K + ℓ) z * ‖q z‖) → ∀ z,
      seriesSum (1 - (K ^ 2)⁻¹) R D q z =
        seriesSum (1 - (K ^ 2)⁻¹) (meanBond (1 - (K ^ 2)⁻¹) R T) (fun z' => D z' - T) q z

/-- `x.s7.modified`, §§7.4–7.5, and the part of (7.31), §7.7, for the modified fields.
(i) The fields `𝖱̃𝖣x_i` and `𝖱̃𝖣|x|²` are strongly measurable in the drift, and at most `Λ ε K²`
and `Λ ε K² (K + |z|)`. (ii) They depend on the drift at a distance `d` through a term which is
exponentially small in `d/K`: two drifts which agree in the square with centre `0` and side `2d +
ℓ` give almost the same field at `z = 0`. (iii) So the covariances in the definition of `Z̃` can be
summed, and `Z̃` and `ã` are not default values. The distant part of the sum is exponentially
small.

Proof. (i) `Flow.Series.Stmt` with the sources `𝖣_z x_i`, at most `Λε`, and `𝖣_z(|x|² + 2∑z_i
x_i)`, at most `Λε(1+|z|)`. (ii) The difference `w` of the two fields solves the equation for the
second drift with the sources `(𝖣_z(b) - 𝖣_z(b'))(x_i + γ w(b))`, which vanish for `|z|_∞ ≤ d`.
(iii) Compare with the drift cut off at the distance `|z|/3` from the two cells, and (P2). -/
def Flow.Modified.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace), g ≤ g₀ → IsRange L g σ K ℓ A →
    IsFreeBond σ K ℓ R → IsCorrection ℓ A D →
    (∀ (z : Fin 2 → ℤ) (i : Fin 2), StronglyMeasurable (fun b => linearField K R D i b z) ∧
      StronglyMeasurable (fun b => squareField K R D b z) ∧
      ∀ b, ‖linearField K R D i b z‖ ≤ logs C g * g ^ (49 / 100 : ℝ) * K ^ 2 ∧
        ‖squareField K R D b z‖ ≤
          logs C g * g ^ (49 / 100 : ℝ) * K ^ 2 * (K + ‖latticePoint z‖)) ∧
    (∀ (b b' : Drift) (d : ℝ) (i : Fin 2), 0 ≤ d →
      (∀ᵐ y ∂volume.restrict (openSquare 0 (2 * d + ℓ)), b y = b' y) →
      ‖linearField K R D i b 0 - linearField K R D i b' 0‖ ≤
        logs C g * K ^ 2 * Real.exp (-(d / (40 * (K + ℓ))))) ∧
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ z : Fin 2 → ℤ,
      |cov[fun b => (K ^ 2)⁻¹ * (linearField K R D 0 b 0).mean,
          fun b => (K ^ 2)⁻¹ * (linearField K R D 0 b z).mean; μ]| ≤
        logs C g * Real.exp (-(‖latticePoint z‖ / (200 * (K + ℓ))))

end PlanarDrift
