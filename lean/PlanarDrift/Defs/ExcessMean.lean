module

public import PlanarDrift.Defs.Excess
public import PlanarDrift.Defs.Running

/-! Subsection 12.4, the objects of Lemma 12.4 (§12.4): the mean displacement `ξ`, the gradient
of `Φ(x) = 𝐄ˣ[p·X_{T_r}]`, stationary fields and their means, the moments (12.22).

**Units.** The paper uses units of `r`. Here all lengths are kept, so `ξ` is a length: the paper's
`ξ` is `ξ/r`, its `𝐞` is `r 𝐞_r`, and `ξ𝐞`, `∇Φ`, `ρ`, `k` are the same. The period cell is
`[0,1)²`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- `ξ(x) = 𝐄ˣ[p·(X_{T_r} - x)]`, §12.4. The integral converges, since `resolventLaw` has
exponential tails. -/
noncomputable def meanShift (η : ℝ) (b : Plane → Plane) (r : ℝ) (p x : Plane) : ℝ :=
  ∫ y, ⟪p, y - x⟫ ∂(resolventLaw η b r x)

/-- `∇Φ = p + ∇ξ`, where `Φ(x) = p·x + ξ(x) = 𝐄ˣ[p·X_{T_r}]`, §12.4. The function `ξ` is of class
`C¹` (`Excess.MeanShiftRegular.Stmt`), and this is the gradient at every point. -/
noncomputable def positionGrad (η : ℝ) (b : Plane → Plane) (r : ℝ) (p x : Plane) : Plane :=
  p + ∇ (meanShift η b r p) x

/-- A random field, given as a function of the drift, is stationary: its value at `x` for the drift
`b(· + z)` is that at `x + z` for the drift `b`, for `z ∈ ℤ²`. -/
def IsStationary {E : Type*} (f : Drift → Plane → E) : Prop :=
  ∀ (b : Drift) (z : Fin 2 → ℤ), ∀ᵐ x,
    f (Drift.shift (latticePoint z) b) x = f b (x + latticePoint z)

/-- `⟨f⟩`, the expectation of the average of `f` over a period cell, §12.4. The cell has the
area one. It is read for the fields of `Excess.FieldsIntegrable.Stmt`, which are bounded for fixed
`r`. -/
noncomputable def stationaryMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Drift) (f : Drift → Plane → E) : E :=
  ∫ b, (∫ x in unitCell, f b x) ∂μ

/-- `𝗆_r ≤ M` for the moments (12.22), §12.4. -/
def GaugeMomentsLE (μ : Measure Drift) (η r M : ℝ) : Prop :=
  ∀ x : Plane, ∫⁻ b : Drift, ENNReal.ofReal (1 + density η b r x ^ 8 + (density η b r x)⁻¹ ^ 8 +
    |stream η b r x| ^ 8 + ‖r • residual η b r x‖ ^ 8) ∂μ ≤ ENNReal.ofReal M

end PlanarDrift
