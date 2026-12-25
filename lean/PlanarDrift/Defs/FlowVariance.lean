module

public import PlanarDrift.Defs.FlowChain
public import PlanarDrift.Defs.Running

/-! Subsection 7.10, the mean displacement and the variance (Proposition 7.14, §§7.9–7.10): the
numbers
for a law on the space of drifts, and the objects of the expansion of the mean square of the
modified field `linearField`, in units of `s`. No Fourier variables: the bilinear form
`𝖡(u,u') = ∫ 𝖱̄u 𝖱̄u'` of Step 2, §7.10, is a sum over the cells. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- `𝔼 ∫_{[0,1)²} |𝐄ˣ[X_{T_r}] - x|² dx`, the first term of (7.35), §7.10. The integral is
finite (`Flow.SquareObservables`). -/
noncomputable def meanSquare (μ : Measure Drift) (η r : ℝ) : ℝ :=
  (∫⁻ b : Drift, (∫⁻ x in unitCell, ‖resolventMean η b r (fun y => y) x - x‖ₑ ^ 2) ∂μ).toReal

/-- `𝔼 ∫_{[0,1)²} 𝐄ˣ[|X_{T_r} - 𝐄ˣ[X_{T_r}]|²] dx`, the first term of (7.36), §7.10. The
integral is finite (`Flow.VarianceSplit`). -/
noncomputable def meanVariance (μ : Measure Drift) (η r : ℝ) : ℝ :=
  (∫⁻ b : Drift, (∫⁻ x in unitCell, ∫⁻ y, ‖y - resolventMean η b r (fun y => y) x‖ₑ ^ 2
    ∂(resolventLaw η b r x)) ∂μ).toReal

/-- The integral over the cell `□_0` of the product of two data. -/
noncomputable def cellProduct {ℓ : ℝ} (w w' : LocalSpace ℓ) : ℝ :=
  ∫ x in openSquare 0 1, w.fn x * w'.fn x

/-- The integral over the plane of `(𝖱u)(𝖱'u')`, §7.10, for a source `u` at `0` and a source
`u'` at `x`, as the sum over the cells `y`. The paper has `𝖱 = 𝖱' = 𝖱̄`. -/
noncomputable def bondProduct {ℓ : ℝ} (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (x : Fin 2 → ℤ) (u u' : SourceSpace) : ℝ :=
  ∑' y, cellProduct (R y u) (R' (y - x) u')

/-- `θ 𝔼 ∫_{□_0} (𝖱̃𝖣x₁)²`, that is `K² ‖W̃₁‖²`, §7.10, since `W̃₁ = -θ 𝖱̃𝖣x₁`. -/
noncomputable def modifiedSquare {ℓ : ℕ} (μ : Measure Drift) (K : ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) : ℝ :=
  (K ^ 2)⁻¹ * ∫ b, cellProduct (linearField K R D 0 b 0) (linearField K R D 0 b 0) ∂μ

/-- `𝔼[𝖡(X, Y)] - 𝖡(𝔼[X], 𝔼[Y])`, §7.10, for random sources `X` at `0` and `Y` at `x`. -/
noncomputable def productCov {ℓ : ℝ} (μ : Measure Drift)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (x : Fin 2 → ℤ)
    (X Y : Drift → SourceSpace) : ℝ :=
  ∫ b, bondProduct R R x (X b) (Y b) ∂μ - bondProduct R R x (∫ b, X b ∂μ) (∫ b, Y b ∂μ)

/-- The covariance of two chains for the form `𝖡`, with `m+1` and `m'+1` corrections, the first
point of the first chain at `0`, and the positions `p`. -/
noncomputable def chainProduct {ℓ : ℕ} {m m' : ℕ} (μ : Measure Drift)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (h : LocalSpace ℓ)
    (p : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ)) : ℝ :=
  productCov μ R (p.2 0)
    (fun b => chainAt (fun _ => centredAt μ D b) (fun _ => R)
      (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ) h)
    (fun b => chainAt (fun _ => centredAt μ D b) (fun _ => R) p.2 h)

/-- `K⁻²` times the sum of these covariances over the positions, §7.10: the analogue of
`strengthTerm`. `R` is the mean bond at `K`. -/
noncomputable def squareTerm {ℓ : ℕ} (μ : Measure Drift) (K : ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (m m' : ℕ) : ℝ :=
  (K ^ 2)⁻¹ * ∑' p : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ),
    chainProduct μ R D (linearHat K R (∫ b, D b ∂μ) 0) p

end PlanarDrift
