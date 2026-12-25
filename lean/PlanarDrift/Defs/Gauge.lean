module

public import PlanarDrift.Defs.Resolvent

/-! The gauge at the length `r`: the density `ρ_r`, the residual `𝐞_r`, the stream function `k_r`
and the coefficient field `𝐚_r = ρ_r I - k_r J` (`x.model.density`, `x.model.gauge`,
(3.1); §3.1).

They are functions of `η`, the field `b`, `r` and the point. The field `𝐚_r` is the pair
`(density η b r, stream η b r)`, see `flux` in `PlanarDrift/Defs/Coarse.lean`.

In units of a length `S` (§5.1, §6.1, §7.1) the gauge is `ρ_r(S·)`, `k_r(S·)`,
`S 𝐞_r(S·)`. This is the gauge at the length `r/S` of the field `b(S·)` with the amplitude `S η`,
because `S²𝓛` is then the operator `-Δ + S η b(S·)·∇` (`u.model.res.sym`). No separate definitions
are needed: use `density (S * η) (fun x => b (S • x)) (r / S)`, or `rescale` of
`Defs/Coarse.lean`. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PlanarDrift

/-- `∇·e = ∂₁e₁ + ∂₂e₂`, for a differentiable field. -/
noncomputable def divergence (e : Plane → Plane) (x : Plane) : ℝ :=
  fderiv ℝ e x (EuclideanSpace.single 0 1) 0 + fderiv ℝ e x (EuclideanSpace.single 1 1) 1

/-- `curl e = ∂₁e₂ - ∂₂e₁`, §3.1, for a differentiable field. -/
noncomputable def curl (e : Plane → Plane) (x : Plane) : ℝ :=
  fderiv ℝ e x (EuclideanSpace.single 0 1) 1 - fderiv ℝ e x (EuclideanSpace.single 1 1) 0

/-- The density `ρ_r = (1+r²𝓛*)⁻¹1`, §3.1: the density at `y` of the measure
`∫ resolventLaw η b r x dx`, the distribution of `X_{T_r}` if the starting point is distributed
according to Lebesgue measure. The integral is finite for every `y`, and the function is continuous
and bounded from above and below by positive constants of `r` and `η`. -/
noncomputable def density (η : ℝ) (b : Plane → Plane) (r : ℝ) (y : Plane) : ℝ :=
  (∫⁻ x, ENNReal.ofReal (r ^ 2)⁻¹ * greenDensity η b (r ^ 2)⁻¹ x y).toReal

/-- The residual `𝐞_r = (1-r²Δ)⁻¹(η ρ_r b)`, (3.1), §3.1. -/
noncomputable def residual (η : ℝ) (b : Plane → Plane) (r : ℝ) (x : Plane) : Plane :=
  ∫ y, (smoothing r (x - y) * (η * density η b r y)) • b y

/-- The stream function `k_r = r² curl 𝐞_r`, (3.1). The residual is of class `C¹`. -/
noncomputable def stream (η : ℝ) (b : Plane → Plane) (r : ℝ) (x : Plane) : ℝ :=
  r ^ 2 * curl (residual η b r) x

end PlanarDrift
