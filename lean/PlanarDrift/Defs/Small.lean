module

public import PlanarDrift.Defs.Resolvent
public import PlanarDrift.Defs.Space

/-! Section 5: the mean of the drift and the linear part of the residual, §5.1, in the
original units. -/

@[expose] public section

open MeasureTheory

namespace PlanarDrift

/-- `𝔼[𝐛(y)]`, a function of the point `y`. It is periodic, with mean zero over the unit cell, by
(P1) and (P3) (`Drift.Mean.Stmt`). The integrand is bounded by one and measurable in `b`. -/
noncomputable def meanDrift (μ : Measure Drift) (y : Plane) : Plane := ∫ b : Drift, b y ∂μ

/-- The centered linear part of the residual, `𝐞_r^lin = G_r * (η𝐛 - 𝔼[η𝐛])`, §5.1, where `G_r` is
`smoothing r`. In the paper, in units of `r`, it is `r 𝐞_r^lin(r ·)`. -/
noncomputable def linearResidual (μ : Measure Drift) (η r : ℝ) (b : Drift) (x : Plane) : Plane :=
  ∫ y, (η * smoothing r (x - y)) • (b y - meanDrift μ y)

end PlanarDrift
