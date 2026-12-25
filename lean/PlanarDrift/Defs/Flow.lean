module

public import PlanarDrift.Defs.Induction

/-! Section 7, the objects of Subsection 7.1 and the parameters (`x.s7.cells`, `x.s7.setting`;
§7.1, §7.2).

**Units of `s`.** In the whole section the length `s` is the unit. A drift `b` with the strength
`η` becomes the drift `Drift.dilate s b = b(s ·)` with the strength `a = s η`, and a law `μ`
becomes `μ.map (Drift.dilate s)`. For an integer `s ≥ 1` the new law satisfies (P1)–(P4) with `Q /
s²` in place of `Q`, and `a² Q / s² = η² Q` (`Flow.Units.Stmt`). So no `s` occurs in the statements
of this section: they are statements about every law with `IsDriftLaw μ Q` and every strength `a ≥
0`. No constant depends on `a`; this is the remark of §7.1, "the drift in `𝓛` is bounded, but by a
large number".

The resolvent `𝖯` is that at the length one, `𝖯_θ = θ(θ+𝓛)⁻¹` is that at the length `K`, with
`θ = K⁻²`, and `𝖧 = (1-σΔ)⁻¹` is the one at the length `√σ` for the strength zero. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- The unit square with centre `z` is `δ`-good, §7.1, in units of `s`: the norm of `𝐞` in
`C^{1/8}` and the excess are at most `δ`. With `σ = runningDiffusivity μ a 1` it is `IsGoodAt μ a 1
δ z 1 b`. -/
def IsGoodCell (a : ℝ) (b : Plane → Plane) (σ δ : ℝ) (z : Plane) : Prop :=
  IsGood (density a b 1) (stream a b 1) (residual a b 1) σ 1 δ z 1

/-- A square of `δ`-good cells, §7.1: the square with centre `z` and side `ℓ` is divided into `ℓ²`
unit squares, and all of them are `δ`-good. The paper has an odd `ℓ`. -/
def IsGoodCells (a : ℝ) (b : Plane → Plane) (σ δ : ℝ) (z : Plane) (ℓ : ℕ) : Prop :=
  ∀ k : Fin 2 → Fin ℓ, IsGoodCell a b σ δ (subCentre z ℓ ℓ k)

/-- The number `λ_j` of §7.1: the supremum over `y` in the closed square `V_j`, with centre `ℓ j`
and side `ℓ`, of the probability `𝐄ʸ[e^{-τ(O_j)}]` of leaving `O_j`, the square with side `3ℓ`,
before an exponential time with mean one. -/
noncomputable def cellExit (a : ℝ) (ℓ : ℕ) (j : Fin 2 → ℤ) (b : Drift) : ℝ≥0∞ :=
  ⨆ y ∈ closure (openSquare ((ℓ : ℝ) • latticePoint j) ℓ),
    ENNReal.ofReal (exitProb (openSquare ((ℓ : ℝ) • latticePoint j) (3 * ℓ)) a b 1 y)

/-- The quantities `Λ` of §7.2, "at most `C (log g⁻¹)^C`": `Λ` with the constant `C` is
`logs C g`. -/
noncomputable def logs (C : ℕ) (g : ℝ) : ℝ := C * (1 + Real.log g⁻¹) ^ C

/-- The parameters of Section 7, §7.2, in units of `s`: the number `g ∈ (0, 1)`, the
diffusivity `σ ∈ [1/2, 2]`, the length `K ∈ [1, 3 g^{-1/3}]`, the odd side `ℓ ≥ 3` of the squares
`U_z`, and the bound `A` of the corrections. The constant `L` bounds the powers of logarithms: `ℓ ≤
Λ` and `A ≤ Λ ε`, with `ε = g^{49/100}`. In the statements `L` comes first, then the constant `C`
of the claim and the bound of `g`; nothing depends on the law or on the strength of the drift. -/
structure IsRange (L : ℕ) (g σ K : ℝ) (ℓ : ℕ) (A : ℝ) : Prop where
  g_mem : g ∈ Ioo (0 : ℝ) 1
  sigma_mem : σ ∈ Icc (1 / 2 : ℝ) 2
  length_mem : K ∈ Icc 1 (3 * g ^ (-(1 / 3) : ℝ))
  odd : Odd ℓ
  three_le : 3 ≤ ℓ
  side_le : (ℓ : ℝ) ≤ logs L g
  size_nonneg : 0 ≤ A
  size_le : A ≤ logs L g * g ^ (49 / 100 : ℝ)

/-- (P2) alone: finite range, the field `independent` of `IsDriftLaw`. -/
def FiniteRange (μ : Measure Drift) : Prop :=
  ∀ U V : Set Plane, IsOpen U → IsOpen V → (∀ x ∈ U, ∀ y ∈ V, 1 ≤ dist x y) →
    ProbabilityTheory.Indep (Drift.sigma U) (Drift.sigma V) μ

/-- (7.6), §7.2, as a hypothesis: a unit square with centre in `ℤ²` is not `δ`-good
with probability at most `p`. For the law of `b(s ·)` it holds with `δ = g^{49/100}` and `p =
g^{P-1}`, `g = g_s`, by `Flow.Anchor.Stmt`. -/
def IsAnchored (μ : Measure Drift) (a σ δ p : ℝ) : Prop :=
  ∀ z : Fin 2 → ℤ, μ {b | ¬IsGoodCell a b σ δ (latticePoint z)} ≤ ENNReal.ofReal p

end PlanarDrift
