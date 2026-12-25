module

public import PlanarDrift.Defs.FlowChain

/-! Subsection 7.6, the modified diffusivity: Proposition 7.11 (`u.s7.moment`; §7.6).

The paper differentiates twice at `p = 0` a function of the Fourier variable. Here the second
moments are written directly: `|y-x|²` is expanded, and the functional of a chain is
`secondMoment`, in which `meanFunctional`, `momentFunctional`, `linearHat` and `squareHat` are the
derivatives of `Ψ_p` and `Φ_p`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- `u.s7.moment`, §7.6: `4(ã - σ)` is the contribution of the mean correction `T = 𝔼[𝖣_0]`
(the term `Δϑ(0)` of the paper) plus the sum over the chains with `m+2 ≥ 2` corrections. All sums
converge absolutely. (For one correction the expectation vanishes.)

Proof: the expansion of `linearField` and `squareField` as in `Flow.Unfold.Stmt`, `𝔼[𝖣'] = 0`, and
stationarity: a chain with first point `z` and last point `z + w` acts on the datum `|z+w+x|²`; the
terms with `z` give `momentFunctional`. Convergence: `Flow.ClusterAll.Stmt`, second clause. -/
def Flow.Moment.Stmt : Prop :=
  ∀ L : ℕ, ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ → IsRange L g σ K ℓ A →
    IsFreeBond σ K ℓ R → IsDriftLaw μ Q → IsCorrection ℓ A D →
    (∀ m : ℕ, Summable fun p : Fin m → Fin 2 → ℤ =>
      ∫ b, secondMoment K (lawBond μ K R D) (∫ d, D d ∂μ)
        (chainAt (fun _ => centredAt μ D b) (fun _ => lawBond μ K R D)
          (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ))
        ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m)) ∂μ) ∧
    HasSum (fun m : ℕ =>
        (1 - (K ^ 2)⁻¹) ^ (m + 1) * diffusivityTerm μ K (lawBond μ K R D) D (m + 1))
      (4 * (modifiedDiffusivity μ σ K R D - σ) -
        (meanFunctional K (lawBond μ K R D) ((∫ d, D d ∂μ) (LocalSpace.sq ℓ)) -
          2 * ∑ i, momentFunctional K (lawBond μ K R D) i
            ((∫ d, D d ∂μ) (LocalSpace.coord ℓ i))))

/-- §7.6, the sizes of the terms: two or three corrections, `Λ ε²`, with a difference
between `K'` and `K` of at most `Λ ε² K⁻²`; five and more, `(Λ ε K)ⁿ`, and `Λ ε⁵ K²` if there are
less than 40. The term with four corrections is `Flow.FourSecond.Stmt`.

Proof: as for `Flow.Orders.Stmt`, with the second clauses of `Flow.ClusterSum.Stmt` and
`Flow.ClusterAll.Stmt`: `|secondMoment S w| ≤ Λ (1+|w|)` times the norm of `S`, up to constants. -/
def Flow.SecondOrders.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
    IsTwoLengths L g σ K K' ℓ A R R' → IsDriftLaw μ Q → IsCorrection ℓ A D →
    (∀ m : ℕ, m = 1 ∨ m = 2 →
      |diffusivityTerm μ K (lawBond μ K R D) D m| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 2 ∧
      |diffusivityTerm μ K' (lawBond μ K' R' D) D m - diffusivityTerm μ K (lawBond μ K R D) D m| ≤
        logs C g * (g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹) ∧
    ∀ m : ℕ,
      |diffusivityTerm μ K (lawBond μ K R D) D m| ≤
        (logs C g * g ^ (49 / 100 : ℝ) * K) ^ (m + 1) ∧
      (4 ≤ m → m < 39 →
        |diffusivityTerm μ K (lawBond μ K R D) D m| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 5 * K ^ 2)

/-- §7.6: the term with four corrections is at most `Λ ε⁴`, although the sum of the absolute
values in `AABB` is of order `ε⁴ K²`. First clause: the sums over the three pairings `ABAB`,
`ABBA`, `AABB` converge absolutely, and each is at most `Λ ε⁴`. Second clause: the term itself
(`Flow.FourChain.Stmt`).

Proof. `ABAB` has three long bonds and `ABBA` two, with the last point close to the first one: the
sums `∑ (1+|x|) w(x)³` and `∑ w(x)²` of the weights are at most `Λ`. For `AABB` let `𝖬` be as in
`Flow.FourShort.Stmt`. By §7.6 the singular part is the square of a function which vanishes
to second order. In physical space: the last pair gives the odd sources `V_i = 𝖬 x̂_i` and one more
source `U`; the bond sums `∑_t 𝖱̄(-t) U` and `∑_t t_i 𝖱̄(-t) V_i` are bounded up to constants, and
`∑_t 𝖱̄(-t) V_i` is bounded (`Flow.MeanSum.Stmt`); and the first operator `𝖬` vanishes on
constants. -/
def Flow.FourSecond.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ → IsRange L g σ K ℓ A →
    IsFreeBond σ K ℓ R → IsDriftLaw μ Q → IsCorrection ℓ A D →
    (∀ c : Fin 4 → Bool, c 0 = false → Fintype.card {i // c i = true} = 2 →
      (Summable fun p : Fin 3 → Fin 2 → ℤ =>
        ∫ b, ∫ b', secondMoment K (lawBond μ K R D) (∫ d, D d ∂μ)
          (chainAt (pairedAt μ D b b' c) (fun _ => lawBond μ K R D)
            (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ)) (p 2) ∂μ ∂μ) ∧
      |diffusivityPairing μ K (lawBond μ K R D) D c| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 4) ∧
    |diffusivityTerm μ K (lawBond μ K R D) D 3| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 4

/-- Proposition 7.11, Proposition "Diffusivity", (7.22), §7.6, in a weaker form, which suffices for
Proposition 4.3: `|ã - σ| ≤ Λ (ε + ε⁵ K²) + g²`, and the
difference between `K'` and `K` is at most `Λ (ε² K⁻² + ε⁴ + ε⁵ K²) + g²`. The proposition of
the paper has `Flow.DiffusivitySharp.Stmt` and `Flow.DiffusivityThree.Stmt`.

Proof: `Flow.Moment.Stmt`, `Flow.SecondOrders.Stmt`, `Flow.FourSecond.Stmt` at `K` and `K'`, and
`Flow.MeanSum.Stmt` (ii) for the contribution of `T`, which is at most `Λ ε` with a difference of
at most `Λ ε² K⁻²`. -/
def Flow.Diffusivity.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
    IsTwoLengths L g σ K K' ℓ A R R' → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |modifiedDiffusivity μ σ K R D - σ| ≤
      logs C g * (g ^ (49 / 100 : ℝ) + (g ^ (49 / 100 : ℝ)) ^ 5 * K ^ 2) + g ^ 2 ∧
    |modifiedDiffusivity μ σ K' R' D - modifiedDiffusivity μ σ K R D| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 4 +
        (g ^ (49 / 100 : ℝ)) ^ 5 * K ^ 2) + g ^ 2

end PlanarDrift
