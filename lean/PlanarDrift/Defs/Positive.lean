module

public import PlanarDrift.Defs.Coarse
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Solutions of the adjoint equation `𝓛* w = 0`, that is `-Δw - η ∇·(w b) = 0`: the sets `𝒫(V)` of
positive solutions in an open set (§4.3), zero flux in an annulus, (8.8), §8.5, and the
radial probability densities `ψ_s` with their potentials (§8.5, §9.1). Nodes
`x.s8.solution`, (8.8), `x.s8.psi`. Used by Sections 8, 9 and 10.

Everything is a function of the amplitude `η`, a field `b : Plane → Plane` with `|b| ≤ 1` and the
open set `V`. Values of a solution outside `V` are arbitrary and have no meaning, so functionals of
`w ∈ 𝒫(V)` read `w` in `V` only. A solution is given with its gradient `p`, which is in `L²` of
every square whose closure lies in `V`. Nothing is asked at the boundary of `V`. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### Solutions -/

/-- `w`, with the gradient `p`, is a continuous weak solution of `𝓛* w = 0` in the open set `V`,
§4.3, §8.3. The paper takes the continuous representative without a word. -/
structure IsAdjointSol (η : ℝ) (b : Plane → Plane) (V : Set Plane) (w : Plane → ℝ)
    (p : Plane → Plane) : Prop where
  continuousOn : ContinuousOn w V
  h1Loc : IsH1Loc V w p
  /-- `∫ (∇w + η w b)·∇φ = 0` for all test functions in `V`. -/
  eqn : ∀ φ, IsTest V φ → ∫ x in V, ⟪p x + (η * w x) • b x, ∇ φ x⟫ = 0

/-- The set `𝒫(V)` of the positive solutions of `𝓛* w = 0` in `V`, §4.3. -/
def posSols (η : ℝ) (b : Plane → Plane) (V : Set Plane) : Set (Plane → ℝ) :=
  {w | (∃ p, IsAdjointSol η b V w p) ∧ ∀ x ∈ V, 0 < w x}

/-- The test functions of (8.8): smooth functions with compact support in the plane, whose
gradient is supported in `V`. For an annulus `V = {d₋ < |y| < d₊}` these are the functions with
compact support in `B_{d₊}` which are constant in a neighborhood of the closed disk `B_{d₋}`. In a
disk `V` they are the test functions `IsTest V`. -/
structure IsFluxTest (V : Set Plane) (φ : Plane → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) φ
  compact : HasCompactSupport φ
  support : tsupport (∇ φ) ⊆ V

/-- The positive solutions with zero flux in `V`, (8.8), §8.5. In a disk these are all
positive solutions. The restriction of a positive solution in a disk to an annulus in this disk has
zero flux. -/
def fluxSols (η : ℝ) (b : Plane → Plane) (V : Set Plane) : Set (Plane → ℝ) :=
  {w | (∃ p, IsAdjointSol η b V w p ∧
    ∀ φ, IsFluxTest V φ → ∫ x in V, ⟪p x + (η * w x) • b x, ∇ φ x⟫ = 0) ∧ ∀ x ∈ V, 0 < w x}

/-! ### Averages over annuli -/

/-- The open annulus `{a < |x - y| < c}` with the centre `y`. -/
def annulus (y : Plane) (a c : ℝ) : Set Plane := {x | a < dist x y ∧ dist x y < c}

/-- A smooth radial function which is positive for `1/3 < |y|² < 2/3` and zero otherwise. -/
noncomputable def ringProfile (y : Plane) : ℝ :=
  expNegInvGlue (‖y‖ ^ 2 - 1 / 3) * expNegInvGlue (2 / 3 - ‖y‖ ^ 2)

/-- The radial probability density `ψ_s = s⁻² ψ(·/s)`, §8.5. The paper fixes any smooth radial
probability density `ψ` with support in `{1/2 < |y| < 1}`; here `ψ` is `ringProfile`, normalized. -/
noncomputable def ringDensity (s : ℝ) (y : Plane) : ℝ :=
  (s ^ 2)⁻¹ * ((∫ x, ringProfile x)⁻¹ * ringProfile (s⁻¹ • y))

/-- The radial solution `φ` of `-Δφ = ψ_s - ψ_{2s}` which vanishes for `|y| ≥ 2s`, §8.5; it is
constant for `|y| ≤ s/2`. Explicitly `φ(y) = ∫_{|y|}^∞ m(t)/(2πt) dt`, where `m(t)` is the integral
of `ψ_s - ψ_{2s}` over the disk `B_t`. -/
noncomputable def ringPotential (s : ℝ) (y : Plane) : ℝ :=
  ∫ t in Ioi ‖y‖, (2 * Real.pi * t)⁻¹ * ∫ z in ball (0 : Plane) t,
    (ringDensity s z - ringDensity (2 * s) z)

end PlanarDrift
