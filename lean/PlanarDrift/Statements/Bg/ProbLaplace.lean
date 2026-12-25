module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Background, nodes `b.laplace.unique` and `b.expmeasure`: a function of time is determined by
its averages over exponential times. It is used for the particle (§1.4), to pass from the law
of the position at the times `T_r` to the law at fixed times.

`b.expmeasure` has no statement: the law of `T_r` is `expMeasure (r²)⁻¹` of Mathlib, and its
density `r⁻² exp(-t/r²)` on `[0,∞)` is its definition there. -/

@[expose] public section

open MeasureTheory Set

namespace PlanarDrift

/-- `b.laplace.unique`. If the Laplace transform of `g` converges absolutely at `Λ` and vanishes on
`[Λ,∞)`, then `g = 0` almost everywhere on `(0,∞)`, and everywhere on `[0,∞)` if `g` is continuous
from the right. Proof: port of an earlier project, which is the case `Λ = 1`; apply it to
`t ↦ exp(-(Λ-1)t) g(t)`. -/
def Bg.LaplaceUnique.Stmt : Prop :=
  ∀ (g : ℝ → ℝ) (Λ : ℝ), IntegrableOn (fun t => Real.exp (-Λ * t) * g t) (Ioi 0) →
    (∀ lam, Λ ≤ lam → ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * g t = 0) →
    (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), g t = 0) ∧
    ((∀ t, 0 ≤ t → ContinuousWithinAt g (Ici t) t) → ∀ t, 0 ≤ t → g t = 0)

end PlanarDrift
