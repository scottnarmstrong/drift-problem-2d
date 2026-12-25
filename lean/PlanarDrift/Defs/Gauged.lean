module

public import PlanarDrift.Defs.Excess
public import PlanarDrift.Defs.Good
public import PlanarDrift.Defs.Gauge
public import PlanarDrift.Defs.Positive
public import PlanarDrift.Defs.Space

/-! Section 8, the setting (§8.1, §8.3, §8.4): weak solutions of `(θ+𝓛)u = f` and
`(θ+𝓛*)w = f`, the equations for the quotient `ζ = w/ρ` and for `u` after multiplication by the
density, and what Section 8 uses about a gauge in a square (`x.s8.unit`).

**The drift** is a pair `(η, b)` of an amplitude and a measurable field with `|b| ≤ 1`, as in
`Defs/Positive.lean`; `𝓛 = -Δ + η b·∇` and `𝓛* w = -Δw - η ∇·(w b)`.

**Units.** The paper takes the side `S` of the good square as the unit of length. Here a gauged
square has any centre `z` and any side `l > 0`, and the norms of `Defs/Norms.lean` are in units of
the side. So the statements hold for the original gauge `ρ_r, k_r, 𝐞_r` and the original drift, and
no change of variables is needed to pass to a smaller square (Lemma 8.1). The paper's `ω` is
`(r/l)²`, its `𝐞` is `l 𝐞(z + l ·)`, and a mass `θ` is `θ l²`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### Weak solutions with a right side and a mass -/

/-- `(θ+𝓛)u = f` in the open set `U`, for a function `u` with the gradient `p`, tested with
`φ ∈ C_c^∞(U)`. It is read for `u`, `p`, `f` in `L²_loc(U)`. For `U` bounded and `θ = 0` it is the
equation of `SolvesDirichlet U 1 (η b)`. -/
def IsWeakDriftSol (U : Set Plane) (η : ℝ) (b : Plane → Plane) (θ : ℝ) (f u : Plane → ℝ)
    (p : Plane → Plane) : Prop :=
  ∀ φ, IsTest U φ →
    ∫ x in U, (⟪p x, ∇ φ x⟫ + (η * ⟪b x, p x⟫ + θ * u x) * φ x) = ∫ x in U, f x * φ x

/-- `(θ+𝓛*)w = f` in the open set `U`, for a function `w` with the gradient `p`. For `θ = 0`, `f =
0` it is the equation in `IsAdjointSol`. The density satisfies it with `θ = r⁻²` and `f = r⁻²`. -/
def IsWeakAdjointSol (U : Set Plane) (η : ℝ) (b : Plane → Plane) (θ : ℝ) (f w : Plane → ℝ)
    (p : Plane → Plane) : Prop :=
  ∀ φ, IsTest U φ →
    ∫ x in U, (⟪p x + (η * w x) • b x, ∇ φ x⟫ + θ * w x * φ x) = ∫ x in U, f x * φ x

/-- `-∇·(𝐚∇u) + 𝐞·∇u = ∇·g + q` in `U`, the first equation of Lemma 8.5, §8.2, with the right
side `G = ∇·g + q`; `p` is the gradient of `u`. -/
def IsGaugedSol (U : Set Plane) (ρ k : Plane → ℝ) (e g : Plane → Plane) (q : Plane → ℝ)
    (p : Plane → Plane) : Prop :=
  IsWeakSol U ρ k g (fun x => q x - ⟪e x, p x⟫) p

/-- `-∇·(𝐚ᵗ∇ζ + ζ𝐞) + θρζ = ∇·g + q` in `U`: the equation of the quotient `ζ = w/ρ` of a solution of
`(θ+𝓛*)w = ∇·g + q`, with the mass `θ` ((3.8), §8.2, §8.3, §8.4, (8.7)). A
solution in `H¹₀(U)` is the *potential* of `∇·g + q` in `U` with the mass `θ`; `p` is the gradient
of `ζ`. -/
def IsQuotientSol (U : Set Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (θ : ℝ) (g : Plane → Plane)
    (q ζ : Plane → ℝ) (p : Plane → Plane) : Prop :=
  IsWeakSol U ρ (-k) (fun x => ζ x • e x + g x) (fun x => q x - θ * (ρ x * ζ x)) p

/-- The functional `φ ↦ ∫_□ (q φ - g·∇φ)`, that is the right side `G = ∇·g + q` in the square with
centre `z` and side `l`. Its norm in `H^{-9/10}(□)`, in units of the side, is
`sourceNorm (1/10) z l (source z l g q)`: in these units `G` is replaced by `l² G(z + l·)`, and the
value on `φ` does not change. Every element of `H^{-9/10}(□)` has this form, by Lemma 6.3 (iii). -/
noncomputable def source (z : Plane) (l : ℝ) (g : Plane → Plane) (q : Plane → ℝ) :
    (Plane → ℝ) → (Plane → Plane) → ℝ :=
  fun φ r => ∫ x in openSquare z l, (q x * φ x - ⟪g x, r x⟫)

/-! ### A square in which the gauge is small -/

/-- The gauge `(ρ, k, 𝐞)` at the length `r`, for the drift `(η, b)`, in the square with centre `z`
and side `l`, and all that Section 8 uses about it: "only (6.1), (8.1),
(8.2) and `σ ∈ [1/2, 2]`", §8.1. The identities are `IsLocalGauge`; (6.1) follows
from them (`Good.GaugePrimal.Stmt`, `Good.GaugeAdjoint.Stmt`). There is no condition `r ≤ l`. A
`δ`-good square is of this kind with `C δ` in place of `δ` (`Good.OfGood.Stmt`), and so are its
subsquares, even if they are shorter than `r` (`Good.Smaller.Stmt`). No constant of a statement may
depend on the bounds of `ρ`, `ρ⁻¹` and `k` in `IsLocalGauge`. -/
structure IsGaugedSquare (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane)
    (σ r δ : ℝ) (z : Plane) (l : ℝ) : Prop where
  eta_pos : 0 < η
  measurable : Measurable b
  norm_le : ∀ x, ‖b x‖ ≤ 1
  length_pos : 0 < r
  side_pos : 0 < l
  sigma_mem : σ ∈ Icc (1 / 2 : ℝ) 2
  delta_pos : 0 < δ
  gauge : IsLocalGauge (openSquare z l) r (fun y => η • b y) ρ k e
  /-- (8.2), §8.1: `(1+ω) ‖𝐞‖_{C^{1/8}(□)} ≤ δ` in units of the side, `ω = (r/l)²`. -/
  residual : ENNReal.ofReal ((1 + (r / l) ^ 2) * l) * holderNorm (1 / 8) z l e ≤ ENNReal.ofReal δ
  /-- (8.1), §8.1: the excess of a subsquare of side `h` is at most
  `δ (l/h)^{1/96}`. -/
  excess : ∀ (y : Plane) (h : ℝ), 0 < h → openSquare y h ⊆ openSquare z l →
    excess y h ρ k σ ≤ ENNReal.ofReal (δ * (l / h) ^ (1 / 96 : ℝ))

/-! ### Good squares for one drift -/

/-- The square with centre `x` and side `S` is `δ`-good at the length `r` for the drift `b`, with
all conditions which Definition 3.5, §3.5, makes: `σ = ā_r ∈ [1/2, 2]`, `δ ∈ (0, 1]`, `S ≥
r`. If `IsGoodAt μ η r δ x S b`, then `good` holds with `σ = runningDiffusivity μ η r`, by
definition.
 The paper has `r ≥ 1` and `σ = ā_r`; neither is used in Section 8. "`□` is `δ`-good" without a
length (§8.1) is `∃ r σ, IsGoodSquare η σ r δ b x S`. -/
structure IsGoodSquare (η σ r δ : ℝ) (b : Drift) (x : Plane) (S : ℝ) : Prop where
  eta_pos : 0 < η
  length_pos : 0 < r
  length_le : r ≤ S
  sigma_mem : σ ∈ Icc (1 / 2 : ℝ) 2
  delta_mem : δ ∈ Ioc (0 : ℝ) 1
  good : IsGood (density η b r) (stream η b r) (residual η b r) σ r δ x S

/-- "The square is `δ`-good" without a length, §8.1, §8.5: it is `δ`-good at some length `r ≤
S`. -/
def IsGoodSomeLength (η δ : ℝ) (b : Drift) (x : Plane) (S : ℝ) : Prop :=
  ∃ σ r, IsGoodSquare η σ r δ b x S

end PlanarDrift
