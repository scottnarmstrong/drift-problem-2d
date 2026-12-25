module

public import PlanarDrift.Defs.FlowThree
public import PlanarDrift.Statements.Flow.Bonds

/-! Subsection 7.6, Lemma 7.12 and Step 2 of the proof of Proposition 7.11, §7.6: the terms which
contain a factor `K⁻²`. They are combinations of `K⁻²` and `K⁻² log K`,
up to smaller errors, so that the combination `three` of three lengths removes them.

A K-independent term disappears in the difference between `K'` and `K`, also after `three`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- Lemma 7.12, Lemma "Short bonds", §7.6, for differences between two lengths in place of
`K∂_K`. The operator `γ(1-γ𝖧)⁻¹` is `γ R` for the free bond `R`. If `K ≥ 4`, then for a short bond
the difference of `three (γ R u)` between `K'` and `K` is at most `Λ K⁻⁴`, up to constants. Here `Λ`
is a power of `ℓ` times a logarithm of `K`.

Proof: if `K ≤ 20ℓ`, then `Flow.FreeBond.Stmt` at the three lengths. Otherwise the kernel of `G` is
`(2πσ)⁻¹ 𝖪₀(|x|/(√σ K))`, and `𝖪₀(τ) = a₀(τ²) + a₁(τ²) log τ` with entire functions, `a₁(0) = -1`.
So `γ² G(x) = α(K) - (2πσ)⁻¹ log |x| + K⁻² (h₀(x) + h₁(x) log K) + q_K(x)` with
`|∇(q_{K'} - q_K)(x)| ≤ Λ K⁻⁴ |x|⁻¹` for `|x| ≤ 5ℓ`. The combination `three` vanishes for `t⁻²` and
`t⁻² log t`. (Without Bessel functions: expand `∫ (1 - e^{-θt}) heat t x dt` and its gradient in
`θ`, §7.6.) -/
def Flow.ShortBond.Stmt : Prop :=
  ∃ C : ℕ, ∀ (σ K K' : ℝ) (ℓ : ℕ) (R : ℝ → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ),
    σ ∈ Icc (1 / 2 : ℝ) 2 → 4 ≤ K → K ≤ K' → K' ≤ 2 * K → 3 ≤ ℓ →
    (∀ k : ℝ, 1 ≤ k → IsFreeBond σ k ℓ (R k)) → ∀ (x : Fin 2 → ℤ) (u : SourceSpace), ‖x‖ ≤ ℓ →
      (three (fun k => (1 - (k ^ 2)⁻¹) • R k x u) K' -
          three (fun k => (1 - (k ^ 2)⁻¹) • R k x u) K).osc ≤
        C * (ℓ : ℝ) ^ C * (1 + Real.log K) * (K ^ 4)⁻¹ * ‖u‖

/-- Lemma 7.6 (ii), third bound, for short bonds, §7.3: the difference between `K'` and `K` of
`𝖱̄ - (1-γ𝖧)⁻¹` is at most `Λ (ε + (εK)³) K⁻²`, up to constants. The paper has `Λ ε K⁻²`; the second
term leads to the error `ε⁵ K`, which Proposition 7.11 contains anyway. `Flow.MeanDot.Stmt` has the
factor `εK`, which is not enough here.

Proof: `docs/mean-resolvent.md`, second part. Of the series `𝖱̄ = R + γ R T R + ⋯` the terms
with one and two factors `T` are estimated with the parity of `T` and the expansion of the bonds at
a distance, which gives `Λ ε` and `Λ ε² K`; the rest as in `Flow.MeanDot.Stmt`, which gives
`(ΛεK)³`. The proof in `Proofs/Flow/MeanShort/` uses the parity once and the equation of the mean
bond instead of the series, and gives the bound `Λ ε K⁻²` of the paper. -/
def Flow.MeanShort.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (T : LocalSpace ℓ →L[ℝ] SourceSpace),
    g ≤ g₀ → IsTwoLengths L g σ K K' ℓ A R R' → IsMeanCorrection ℓ A T →
    ∀ (x : Fin 2 → ℤ) (u : SourceSpace), ‖x‖ ≤ ℓ →
      ((meanBond (1 - (K' ^ 2)⁻¹) R' T x u - R' x u) -
          (meanBond (1 - (K ^ 2)⁻¹) R T x u - R x u)).osc ≤
        logs C g * (g ^ (49 / 100 : ℝ) + (g ^ (49 / 100 : ℝ) * K) ^ 3) * (K ^ 2)⁻¹ * ‖u‖

/-- §7.6, for the free bond: the sums over all positions, `Flow.FreeSum.Stmt`, are affine
functions of `θ = K⁻²` up to `C ℓ^C K⁻⁴`, with coefficients which do not depend on `K`.

Proof: as `Flow.Torus.Stmt`. On the periodic functions with mean zero `(θ-σΔ)⁻¹` is bounded
uniformly in `θ ∈ [0,1]`, and by the resolvent identity it differs from `B - θB²`, `B = (-σΔ)⁻¹`, by
at most `Cθ²`. -/
def Flow.FreeTaylor.Stmt : Prop :=
  ∃ C : ℕ, ∀ (σ : ℝ) (ℓ : ℕ), σ ∈ Icc (1 / 2 : ℝ) 2 → 3 ≤ ℓ →
    ∃ (S₀ S₁ : SourceSpace →L[ℝ] LocalSpace ℓ) (O₀ O₁ : Fin 2 → SourceSpace →L[ℝ] LocalSpace ℓ),
      (‖S₀‖ ≤ C * (ℓ : ℝ) ^ C ∧ ‖S₁‖ ≤ C * (ℓ : ℝ) ^ C ∧
        ∀ i, ‖O₀ i‖ ≤ C * (ℓ : ℝ) ^ C ∧ ‖O₁ i‖ ≤ C * (ℓ : ℝ) ^ C) ∧
      ∀ (K : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ), 1 ≤ K → IsFreeBond σ K ℓ R →
        ∀ u : SourceSpace,
          ‖∑' x, R x u - (K ^ 2 * u.integral) • LocalSpace.one ℓ - S₀ u - (K ^ 2)⁻¹ • S₁ u‖ ≤
            C * (ℓ : ℝ) ^ C * (K ^ 4)⁻¹ * ‖u‖ ∧
          (u.IsOdd → ∀ i : Fin 2,
            (∑' x : Fin 2 → ℤ, (x i : ℝ) • R x u - O₀ i u - (K ^ 2)⁻¹ • O₁ i u).osc ≤
              C * (ℓ : ℝ) ^ C * (K ^ 4)⁻¹ * ‖u‖)

/-- §7.6, the contribution of `ϑ`: it is an affine function of `K⁻²` up to `Λ ε² K⁻⁴`, with
coefficients which do not depend on `K`. So the difference of `three` between `K'` and `K` is at
most `Λ ε² K⁻⁴`.

Proof: `Flow.FreeTaylor.Stmt`. Let `S(u) = ∑_x R x u` up to the multiple of one. Since `T` vanishes
on constants, `v = T ∑_x 𝖱̄ x u` solves `v = T S u + γ T S v`, and the functionals `Ψ`, `Ψ_i` are
`∫u + γ∫v` and `∫x_i u + γ(∫x_i v + ∑_y y_i ∫T 𝖱̄ y u)`; see `Flow.MeanSum.Stmt`. The part with one
factor `T` does not depend on `K`. -/
def Flow.MeanMoment.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ A : ℝ) (ℓ : ℕ)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace), g ≤ g₀ → IsMeanCorrection ℓ A T →
    ∃ c₀ c₁ : ℝ, ∀ (K : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ),
      IsRange L g σ K ℓ A → IsFreeBond σ K ℓ R →
      |meanMoment K R T - c₀ - c₁ * (K ^ 2)⁻¹| ≤
        logs C g * (g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 4)⁻¹

/-- §7.6, two corrections: after the combination of three lengths the difference between `K'`
and `K` is at most `Λ (ε² K⁻⁴ + ε³ K⁻² + ε⁵ K)`. (The last term is not in the paper, see
`Flow.MeanShort.Stmt`.)

Proof: there is one cluster, so the bond is short. Replace the functionals and the functions
`linearHat`, `squareHat` by those for `T = 0` (`Flow.MeanSum.Stmt`), and the mean bond by the free
bond (`Flow.MeanShort.Stmt`): this changes the difference between two lengths by at most
`Λ (ε³ K⁻² + ε⁵ K)`. Then `K` enters only through `γ R`, and `Flow.ShortBond.Stmt` applies. For the
factor `γ_k = 1 - k⁻²` in the first step write `γ_k E_k = γ_k (E_k - E_{K/4}) + γ_k E_{K/4}`, where
`E_k` is the change at the length `k`; `three γ` is constant, so the last part disappears. -/
def Flow.PairThree.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R : ℝ → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
    IsThreeLengths L g σ K K' ℓ A R → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |three (fun k => (1 - (k ^ 2)⁻¹) * diffusivityTerm μ k (lawBond μ k (R k) D) D 1) K' -
        three (fun k => (1 - (k ^ 2)⁻¹) * diffusivityTerm μ k (lawBond μ k (R k) D) D 1) K| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 4)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 3 * (K ^ 2)⁻¹ +
        (g ^ (49 / 100 : ℝ)) ^ 5 * K)

/-- §7.6, three corrections: the term is at most `Λ ε³`, and its difference between `K'` and `K` is
at most `Λ ε³ K⁻²`. (`Flow.SecondOrders.Stmt` has `ε²` in place of `ε³`.) Proof: there is one
cluster; as there. -/
def Flow.TripleStep.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
    IsTwoLengths L g σ K K' ℓ A R R' → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |diffusivityTerm μ K (lawBond μ K R D) D 2| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 3 ∧
    |diffusivityTerm μ K' (lawBond μ K' R' D) D 2 - diffusivityTerm μ K (lawBond μ K R D) D 2| ≤
      logs C g * (g ^ (49 / 100 : ℝ)) ^ 3 * (K ^ 2)⁻¹

end PlanarDrift
