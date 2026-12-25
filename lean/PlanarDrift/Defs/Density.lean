module

public import PlanarDrift.Defs.Induction
public import PlanarDrift.Defs.Positive
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Definitions of Sections 9 and 10 (the logarithm of the density, moments): the Harnack ratio
`H_r` (4.7), the logarithmic averages and their suprema `D_r` over positive solutions,
the linear term `Z_s` of an octave, the local terms `Γ_a`, the norms `Θ_d`, the event `𝒲_d(x)` and
the numbers `𝖬_r(z)`.

Everything is a function of `η`, a field `b : Plane → Plane` with `|b| ≤ 1`, lengths and points; a
drift `b : Drift` is used as a field. The suprema are real numbers, `sSup` of the values of a
functional on `posSols` or `fluxSols`. They are the suprema of the paper because these sets of
values are not empty and bounded for each field, which is part of the statements about them in
`Statements/Density/Suprema.lean`, together with measurability and locality. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### The order of the constants -/

/-- "Assume `𝒮(R)`. If `P ≥ P₀`, and `η` is small depending on `P`, `C_*` and the law, then `X`."
This is the order of `docs/constants.md` for every statement of Sections 9 and 10 which uses the
induction statement (§4.1). Numbers which are fixed before `P₀` depend neither on `P` nor on
`C_*`. The arguments of `X` are `C_*`, `P`, `η` and `R`. -/
def UnderInduction (μ : Measure Drift) (Q P₀ : ℝ) (X : ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 1 ≤ R →
    Induction μ Q η Cst P R → X Cst P η R

/-! ### Logarithmic averages and suprema over positive solutions -/

/-- The Harnack ratio `H_r(x, y)`, (4.7), §4.4: the supremum of
`max (w(x)/w(y), w(y)/w(x))` over `w ∈ 𝒫(B_{3r}(x))`. It is read for `|x - y| ≤ r`. -/
noncomputable def harnackRatio (η : ℝ) (b : Plane → Plane) (r : ℝ) (x y : Plane) : ℝ :=
  sSup ((fun w => max (w x / w y) (w y / w x)) '' posSols η b (ball x (3 * r)))

/-- `M_r(y; w)`, §9.2: the average of `log w` over the square with centre `y` and side `r`. -/
noncomputable def logMean (r : ℝ) (y : Plane) (w : Plane → ℝ) : ℝ :=
  ⨍ x in openSquare y r, Real.log (w x)

/-- `D_r(y, v)`, §9.2: the supremum of `|M_r(y; w) - M_r(y + r v; w)|` over `w ∈ 𝒫(B_{5r}(y))`. It
is read for `|v|_∞ ≤ 1`. -/
noncomputable def neighborSup (η : ℝ) (b : Plane → Plane) (r : ℝ) (y v : Plane) : ℝ :=
  sSup ((fun w => |logMean r y w - logMean r (y + r • v) w|) '' posSols η b (ball y (5 * r)))

/-- `M̄_s(y; w)`, §9.2: an average of `log w` over an annulus with radii of order `s`. -/
noncomputable def ringLogMean (s : ℝ) (y : Plane) (w : Plane → ℝ) : ℝ :=
  ∫ x, ringDensity s (x - y) * logMean (s / 16) x w

/-! ### The linear term of an octave -/

/-- `Z_s(a)`, (9.4), §9.1, for the gauge at the length `ℓ`: minus the integral of
`𝐞_ℓ · ∇φ_s(· - a)` with `φ_s = ā_ℓ⁻¹ ringPotential s`, §9.1. -/
noncomputable def octaveTerm (μ : Measure Drift) (η ℓ s : ℝ) (a : Plane) (b : Drift) : ℝ :=
  -((runningDiffusivity μ η ℓ)⁻¹ * ∫ x, ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫)

/-- The centre of the cell of the grid with side `ℓ` which contains `x`. -/
noncomputable def cellCentre (ℓ : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 fun i => ℓ * (⌊x i / ℓ⌋ + 1 / 2)

/-- `f⁽ⁿ⁾(x)` of §9.1, without paths (`docs/design.md`, D2): `P^D_ℓ f(x) - f(x) P^D_ℓ 1(x)`, where
`D` is the square with side `(2n+1)ℓ` and the centre of the cell of side `ℓ` which contains `x`. In
the paper the particle stays in the disk `B_{nℓ}(x)`; here the domain is the same for all points of
a cell. It is determined by the field in `D`. -/
noncomputable def localIncrement (η : ℝ) (b : Plane → Plane) (ℓ n : ℝ) (f : Plane → ℝ) (x : Plane) :
    ℝ :=
  killedMean (openSquare (cellCentre ℓ x) ((2 * n + 1) * ℓ)) η b ℓ f x -
    f x * (killedLaw (openSquare (cellCentre ℓ x) ((2 * n + 1) * ℓ)) η b ℓ x).real univ

/-! ### Local terms -/

/-- `Γ_a(w)`, (9.11), §9.2: the logarithm of an average minus an average of the logarithm, at
the length `h`. -/
noncomputable def logGap (h : ℝ) (a : Plane) (w : Plane → ℝ) : ℝ :=
  Real.log (∫ x, ringDensity h (x - a) * w x) - logMean h a w

/-- A positive solution in `B_t(a)` which is determined by the field in `B_{2t}(a)`: the solution of
`𝓛* w = 1_{B_{2t}(a) ∖ B_t(a)}` in `B_{2t}(a)` with zero boundary values. This is difference V7 of
`docs/differences.md`: it is not the solution `w_a` of §9.2, which has boundary values one on
`∂B_t(a)` and is determined by the field in `B_t(a)`. The proofs use of `w_a` only that it is one
positive solution in `B_t(a)`, given by the field near `a` in a way which commutes with
translations. -/
noncomputable def localSol (η : ℝ) (b : Plane → Plane) (t : ℝ) (a : Plane) : Plane → ℝ :=
  killedAdjoint (ball a (2 * t)) η b 0 ((ball a t)ᶜ.indicator 1)

/-- The local term `Γ_a^F`, §9.2, `F ≥ 8`, with `localSol` in place of `w_a` (difference V7). It is
`Γ_a` of a positive solution in `B_{Fh}(a)`, and it is determined by the field in `B_{2Fh}(a)`; in
the paper by the field in `B_{Fh}(a)`. So Lemma 9.5 has squares of side `4Fh + 1` and not
`2Fh + 1`. -/
noncomputable def localTerm (η : ℝ) (b : Plane → Plane) (F h : ℝ) (a : Plane) : ℝ :=
  logGap h a (localSol η b (F * h) a)

/-! ### Positive solutions in a disk: `Θ_d(x)` and the event `𝒲_d(x)` -/

/-- `Θ_d(x)`, §10.1: the normalized norm of `H_d(x, ·)` in `L⁴(B_d(x))`. -/
noncomputable def theta (η : ℝ) (b : Plane → Plane) (d : ℝ) (x : Plane) : ℝ :=
  (⨍ y in ball x d, harnackRatio η b d x y ^ 4) ^ (1 / 4 : ℝ)

/-- The rectangle `U = x + (d/4, 6d) × (-d, d)` of §10.1. -/
def tubeDomain (d : ℝ) (x : Plane) : Set Plane :=
  {y | d / 4 < y 0 - x 0 ∧ y 0 - x 0 < 6 * d ∧ |y 1 - x 1| < d}

/-- The disk `K` with radius `d/4` and centre `x + (3/4) d e₁`, §10.1. -/
def tubeTarget (d : ℝ) (x : Plane) : Set Plane :=
  ball (x + EuclideanSpace.single 0 (3 / 4 * d)) (d / 4)

/-- The disk `K'` with radius `d/16` and centre `x + 4 d e₁`, §10.1. -/
def tubeStart (d : ℝ) (x : Plane) : Set Plane :=
  ball (x + EuclideanSpace.single 0 (4 * d)) (d / 16)

/-- The solution `v` of `d² 𝓛 v = 1_K` in `U` with zero boundary values, §10.1: `d² v(y)` is the
mean time which a particle started at `y` spends in `K` before it leaves `U`. -/
noncomputable def tubeTime (η : ℝ) (b : Plane → Plane) (d : ℝ) (x y : Plane) : ℝ :=
  (d ^ 2)⁻¹ * (killedGreen (tubeDomain d x) η b 0 y).real (tubeTarget d x)

/-- The event `𝒲_d(x)`, §10.1: `v ≥ γ` on `K'`. -/
def tubeEvent (η γ d : ℝ) (x : Plane) : Set Drift :=
  {b | ∀ y ∈ tubeStart d x, γ ≤ tubeTime η b d x y}

/-! ### Averages of the weighted drift -/

/-- Admissible fields, §10.3: `ψ ∈ C²_c(□₁(0); ℝ²)` with `‖ψ‖_{C²} ≤ 1`, for the maximum of the
suprema of `ψ` and of its derivatives of order one and two. -/
structure IsAdmissible (ψ : Plane → Plane) : Prop where
  contDiff : ContDiff ℝ 2 ψ
  support : tsupport ψ ⊆ openSquare 0 1
  bound : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ψ x‖ ≤ 1

/-- `u`, with the gradient `p`, is a solution in `H¹(□_{3r}(z))` of the equation (10.9),
`(θ r⁻² + 𝓛*) u = θ λ r⁻²`, §10.3. Such a function is in `L⁴` of the square by `Bg.H1Lp.Stmt`.
-/
structure IsFamilySol (η : ℝ) (b : Plane → Plane) (r : ℝ) (z : Plane) (θ lam : ℝ) (u : Plane → ℝ)
    (p : Plane → Plane) : Prop where
  isH1 : IsH1 (openSquare z (3 * r)) u p
  eqn : ∀ φ, IsTest (openSquare z (3 * r)) φ →
    ∫ x in openSquare z (3 * r), (⟪p x + (η * u x) • b x, ∇ φ x⟫ + θ / r ^ 2 * (u x * φ x)) =
      θ * lam / r ^ 2 * ∫ x in openSquare z (3 * r), φ x

/-- The numbers `M ≥ 0` with which (10.10), §10.3, holds for all admissible `ψ`, all
`θ ∈ [0, 1]`, `λ ∈ ℝ` and all solutions in `H¹(□_{3r}(z))`. The norm of `u` in `L⁴` is finite by
`Bg.H1Lp.Stmt`, so `toReal` loses nothing. -/
def averageBounds (η : ℝ) (b : Plane → Plane) (r : ℝ) (z : Plane) : Set ℝ :=
  {M | 0 ≤ M ∧ ∀ (ψ : Plane → Plane) (θ lam : ℝ) (u : Plane → ℝ) (p : Plane → Plane),
    IsAdmissible ψ → θ ∈ Icc (0 : ℝ) 1 → IsFamilySol η b r z θ lam u p →
    r⁻¹ * |∫ y, ⟪ψ (r⁻¹ • (y - z)), (η * u y) • b y⟫| ≤
      M * ((avgNorm 4 z (3 * r) u).toReal + |lam|)}

/-- `𝖬_r(z)`, the least of these numbers, §10.3. -/
noncomputable def averageBound (η : ℝ) (b : Plane → Plane) (r : ℝ) (z : Plane) : ℝ :=
  sInf (averageBounds η b r z)

end PlanarDrift
