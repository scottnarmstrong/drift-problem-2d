module

public import PlanarDrift.Defs.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! The resolvents of `𝓛 = -Δ + η b·∇` in the plane and in bounded open sets, as measures
(`x.model.res.kernel`, `x.model.killed`; §1.1, §1.4, §5.1, §7.1, §7.3).

Everything is a function of the amplitude `η`, a field `b : Plane → Plane` with `|b| ≤ 1` and points
of the plane. A drift in units of a length `S` has the amplitude `S η` and the field `b(S ·)`. The
values depend only on the class of `b`.

**The definition is literal.** `greenDensity η b θ x y` is the integral kernel of `(θ+𝓛)⁻¹`, given
by two series.
1. If `θ ≥ 16 η²`, then `(θ+𝓛)⁻¹ = ∑ₙ A (-η b·∇ A)ⁿ` with `A = (θ-Δ)⁻¹`. The series converges
   geometrically, since `∫ |∇A| ≤ (π/2) θ^{-1/2}`, so that each factor is at most `π/8`.
2. For all `θ > 0`, with `m = 16 η²` and `B = (θ+m+𝓛)⁻¹`, `(θ+𝓛)⁻¹ = ∑ₖ (m B)ᵏ B`. The terms are
   nonnegative. This is the series of §7.3.

In an open set `U` the second series is `∑ₖ (m B 1_K)ᵏ B = (θ + m 1_{ℝ²∖K} + 𝓛)⁻¹` for a closed set
`K ⊂ U`. (The particle is observed at the times of a Poisson process with the rate `m`, and it is
killed if it is not in `K`.) The rate `m` tends to infinity first, then `K` increases to `U`. Both
limits are monotone. That `killedGreen U η b θ` gives the solutions in `H¹₀(U)` of
`(θ+𝓛)u = f` is the statement of `u.model.killed.exist`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### Kernels of constant coefficients -/

/-- The heat kernel of the plane, `(4πt)⁻¹ e^{-|x|²/4t}`, for `t > 0`. -/
noncomputable def heat (t : ℝ) (x : Plane) : ℝ :=
  (4 * Real.pi * t)⁻¹ * Real.exp (-(‖x‖ ^ 2 / (4 * t)))

/-- The kernel of `(θ-Δ)⁻¹`, `θ > 0`, by subordination. It is finite for `x ≠ 0`. The kernel `G` of
§5.1 is `yukawa 1`, and `σ⁻¹ yukawa (θ/σ)` is the kernel of `(θ-σΔ)⁻¹`. -/
noncomputable def yukawa (θ : ℝ) (x : Plane) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) * heat t x

/-- The kernel `G_r` of `(1-r²Δ)⁻¹`, §5.2. It is positive with integral one. -/
noncomputable def smoothing (r : ℝ) (x : Plane) : ℝ := (r ^ 2)⁻¹ * yukawa (r ^ 2)⁻¹ x

/-! ### The resolvent in the plane -/

/-- The kernel of `A (-η b·∇ A)ⁿ` with `A = (θ-Δ)⁻¹`. -/
noncomputable def bornTerm (η : ℝ) (b : Plane → Plane) (θ : ℝ) : ℕ → Plane → Plane → ℝ
  | 0, x, y => yukawa θ (x - y)
  | n + 1, x, y => -∫ z, bornTerm η b θ n x z * (η * ⟪b z, ∇ (yukawa θ) (z - y)⟫)

/-- The kernel of `(θ+𝓛)⁻¹` for `θ ≥ 16 η²`. The sum is nonnegative for almost every `y`. -/
noncomputable def bornDensity (η : ℝ) (b : Plane → Plane) (θ : ℝ) (x y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (∑' n, bornTerm η b θ n x y)

/-- The kernel of `(m B 1_K)ᵏ B` with `B = (θ+m+𝓛)⁻¹`, for `θ + m ≥ 16 η²`. -/
noncomputable def observedTerm (η : ℝ) (b : Plane → Plane) (θ m : ℝ) (K : Set Plane) :
    ℕ → Plane → Plane → ℝ≥0∞
  | 0, x, y => bornDensity η b (θ + m) x y
  | k + 1, x, y => ENNReal.ofReal m *
      ∫⁻ z in K, observedTerm η b θ m K k x z * bornDensity η b (θ + m) z y

/-- The kernel of `(θ + m 1_{ℝ²∖K} + 𝓛)⁻¹`, for `θ + m ≥ 16 η²`. -/
noncomputable def observedDensity (η : ℝ) (b : Plane → Plane) (θ m : ℝ) (K : Set Plane)
    (x y : Plane) : ℝ≥0∞ :=
  ∑' k, observedTerm η b θ m K k x y

/-- The kernel of `(θ+𝓛)⁻¹` in the plane, `θ > 0`. As a function of `y` it is the density of
`green η b θ x`, and `∫ f(x) greenDensity η b θ x y dx = (θ+𝓛*)⁻¹f(y)`. -/
noncomputable def greenDensity (η : ℝ) (b : Plane → Plane) (θ : ℝ) (x y : Plane) : ℝ≥0∞ :=
  observedDensity η b θ (16 * η ^ 2) univ x y

/-- The measure `(θ+𝓛)⁻¹(x, dy)`, `θ > 0`. Its mass is `θ⁻¹`. -/
noncomputable def green (η : ℝ) (b : Plane → Plane) (θ : ℝ) (x : Plane) : Measure Plane :=
  volume.withDensity (greenDensity η b θ x)

/-- The law of `X_{T_r}` for the particle which starts at `x`, that is, the probability measure
`(1+r²𝓛)⁻¹(x, dy)`, (1.8), §1.4. -/
noncomputable def resolventLaw (η : ℝ) (b : Plane → Plane) (r : ℝ) (x : Plane) : Measure Plane :=
  ENNReal.ofReal (r ^ 2)⁻¹ • green η b (r ^ 2)⁻¹ x

/-- `𝖯_r f(x)`, (1.8), for functions with values in `ℝ` or in the plane. It is read for `f`
bounded and measurable or of polynomial growth, which are integrable for `resolventLaw η b r x`. For
functions with values in `[0,∞]` use `∫⁻ y, f y ∂(resolventLaw η b r x)`. -/
noncomputable def resolventMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (η : ℝ)
    (b : Plane → Plane) (r : ℝ) (f : Plane → E) (x : Plane) : E :=
  ∫ y, f y ∂(resolventLaw η b r x)

/-! ### The resolvent in an open set -/

/-- The points of `U` whose distance from the complement is at least `1/(n+1)`: closed sets, which
increase to the open set `U`. -/
def innerSet (U : Set Plane) (n : ℕ) : Set Plane := {x | ∀ y ∉ U, 1 / ((n : ℝ) + 1) ≤ dist x y}

/-- The kernel of `(θ+𝓛)⁻¹` in the open set `U` with zero boundary values, for `θ > 0`, or for
`θ = 0` if `U` is bounded; every `η` is allowed, also `η = 0`. The infimum is over the rates with
`θ + 16 η² + m > 0`, for which the series are defined; for `η = θ = 0` this excludes `m = 0`. The
kernel vanishes outside `U × U` (for almost every `y`). -/
noncomputable def killedDensity (U : Set Plane) (η : ℝ) (b : Plane → Plane) (θ : ℝ)
    (x y : Plane) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨅ (m : ℕ) (_ : 0 < θ + (16 * η ^ 2 + m)),
    observedDensity η b θ (16 * η ^ 2 + m) (innerSet U n) x y

/-- The measure `(θ+𝓛)⁻¹(x, dy)` in `U` with zero boundary values. -/
noncomputable def killedGreen (U : Set Plane) (η : ℝ) (b : Plane → Plane) (θ : ℝ) (x : Plane) :
    Measure Plane :=
  volume.withDensity (killedDensity U η b θ x)

/-- `(θ+𝓛)⁻¹f(x)` in `U` with zero boundary values, for `f ∈ L²(U)` or bounded. It is zero for
`x ∉ U`. -/
noncomputable def killedSol (U : Set Plane) (η : ℝ) (b : Plane → Plane) (θ : ℝ) (f : Plane → ℝ)
    (x : Plane) : ℝ :=
  ∫ y, f y ∂(killedGreen U η b θ x)

/-- `(θ+𝓛*)⁻¹f(y)` in `U` with zero boundary values, for a bounded measurable `f`: the same kernel,
integrated over its first variable (`𝖦*` in §10.1 is the case `θ = 0`). -/
noncomputable def killedAdjoint (U : Set Plane) (η : ℝ) (b : Plane → Plane) (θ : ℝ) (f : Plane → ℝ)
    (y : Plane) : ℝ :=
  ∫ x, (killedDensity U η b θ x y).toReal * f x

/-- The law of `X_{T_r}`, restricted to the event that the particle stays in `U` up to the time
`T_r`: the measure `𝖯_r^U(x, dy)` with `𝖯_r^U = (1+r²𝓛)⁻¹` in `U`, §5.2, §7.1. -/
noncomputable def killedLaw (U : Set Plane) (η : ℝ) (b : Plane → Plane) (r : ℝ) (x : Plane) :
    Measure Plane :=
  ENNReal.ofReal (r ^ 2)⁻¹ • killedGreen U η b (r ^ 2)⁻¹ x

/-- `𝖯_r^U f(x)`. For `η = 0` and `r = √σ` this is `(1-σΔ)⁻¹f(x)` in `U`, the operator `𝖧^U` of
§7.1. -/
noncomputable def killedMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set Plane)
    (η : ℝ) (b : Plane → Plane) (r : ℝ) (f : Plane → E) (x : Plane) : E :=
  ∫ y, f y ∂(killedLaw U η b r x)

/-- `w_U(x) = 1 - 𝖯_r^U 1(x)`, the probability that the particle which starts at `x` leaves `U`
before the time `T_r` (design D2; §7.1). It is one outside `U`. -/
noncomputable def exitProb (U : Set Plane) (η : ℝ) (b : Plane → Plane) (r : ℝ) (x : Plane) : ℝ :=
  1 - (killedLaw U η b r x).real univ

end PlanarDrift
