module

public import PlanarDrift.Defs.Flow
public import PlanarDrift.Defs.FlowSpace
public import PlanarDrift.Statements.Bg.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Section 7, the operators (Definition 7.4, `x.s7.resolvents`, `x.s7.localspace`,
`x.s7.meanop`, `x.s7.meanres`, `x.s7.modified`, `x.s7.chain`, `x.s7.cluster`; §§7.2–7.3,
§§7.4–7.5, §§7.5–7.6). Units of `s`, see `Defs/Flow.lean`; always `θ = K⁻²` and `γ = 1-θ`.

**Local coordinates.** An operator from functions near `z' ∈ ℤ²` to functions near `z ∈ ℤ²` is a
bounded operator between two fixed spaces: *data* `h ∈ LocalSpace ℓ`, functions in the square `U_0
= openSquare 0 ℓ`, and *sources* `u ∈ SourceSpace`, functions which vanish outside `(-1,1)²`. The
datum of a function `f` at `z` is `f(z + ·)` in `U_0`, and a source `u` at `z` is the function `u(·
- z)`. So a function of `ℤ²` with values in the data takes the place of a function on the plane,
and the weights are functions on `ℤ²`; the spaces `𝒴_n` of §7.4 are not needed.

* A correction is an operator from data to sources, `D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace`,
for the point `z = 0`; the correction at `z` is `D (Drift.shift z b)`.
* A bond is a family `R x`, `x ∈ ℤ²`, of operators from sources to data: `R x u` is the datum at
`z` of the image of the source `u` at `z'`, for `z - z' = x`.

The objects which are described by a property (corrections, the free bond `(1-γ𝖧)⁻¹`) are
hypotheses of the statements, `IsCorrection` and `IsFreeBond`; `Flow.Corrections.Stmt` and
`Flow.FreeBond.Stmt` say that they exist. All others are given by literal series in the space of
bounded operators, and the statements contain the convergence (rule J). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient

namespace PlanarDrift

/-! ### Functions on the spaces of data and sources -/

namespace LocalSpace

variable {ℓ : ℝ}

/-- The coordinate `x_i` as a datum. -/
noncomputable def coord (ℓ : ℝ) (i : Fin 2) : LocalSpace ℓ :=
  ofContDiff ℓ (fun x => x i) (by fun_prop)

/-- The function `|x|²` as a datum. -/
noncomputable def sq (ℓ : ℝ) : LocalSpace ℓ :=
  ofContDiff ℓ (fun x => ‖x‖ ^ 2) (contDiff_norm_sq ℝ)

/-- The integral of a datum over the cell `□_0`. -/
noncomputable def mean (w : LocalSpace ℓ) : ℝ := ∫ x in openSquare 0 1, w.fn x

/-- The integral of `x_i w` over the cell `□_0`. -/
noncomputable def moment (i : Fin 2) (w : LocalSpace ℓ) : ℝ := ∫ x in openSquare 0 1, x i * w.fn x

end LocalSpace

namespace SourceSpace

/-- The integral of a source. -/
noncomputable def integral (u : SourceSpace) : ℝ := ∫ x, u.fn x

/-- The integral of `x_i u` for a source `u`. -/
noncomputable def moment (i : Fin 2) (u : SourceSpace) : ℝ := ∫ x, x i * u.fn x

end SourceSpace

/-- The symmetries of the square `(-1,1)²`, (P3). -/
def IsSquareSymm (O : Plane ≃ₗᵢ[ℝ] Plane) : Prop := O '' openSquare 0 2 = openSquare 0 2

/-- `T` commutes with the linear isometry `O`: `T(h ∘ O) = (Th) ∘ O`. -/
def CommutesWith {ℓ : ℝ} (O : Plane ≃ₗᵢ[ℝ] Plane) (T T' : LocalSpace ℓ →L[ℝ] SourceSpace) : Prop :=
  ∀ h h' : LocalSpace ℓ, h'.fn =ᵐ[volume] h.fn ∘ O → (T' h').fn =ᵐ[volume] (T h).fn ∘ O

/-! ### The corrections -/

/-- The function `ω` of §7.2: smooth, supported in `(-1,1)²`, invariant under the symmetries of the
square, and `∑_z ω(· - z) = 1`. It exists by `Bg.LatticePartition.Stmt`. -/
structure IsWindow (ω : Plane → ℝ) : Prop where
  test : IsTest (openSquare 0 2) ω
  nonneg : ∀ x, 0 ≤ ω x
  sum : ∀ x, ∑ᶠ k : Fin 2 → ℤ, ω (x - latticePoint k) = 1
  symm : ∀ x : Plane, ω !₂[-x 0, x 1] = ω x ∧ ω !₂[x 1, x 0] = ω x

/-- The function `ω (𝖯^U - 𝖧^U)(h - ⨍_U h)` of (7.7) for `U = U_0 = openSquare 0 ℓ`, §7.2.
-/
noncomputable def localDifference (ω : Plane → ℝ) (ℓ a σ : ℝ) (b : Plane → Plane) (h : Plane → ℝ)
    (x : Plane) : ℝ :=
  ω x * (killedMean (openSquare 0 ℓ) a b 1 (fun y => h y - ⨍ y' in openSquare 0 ℓ, h y') x -
    killedMean (openSquare 0 ℓ) 0 b (√σ) (fun y => h y - ⨍ y' in openSquare 0 ℓ, h y') x)

/-- What Section 7 uses about the corrections `𝖣_z` of Definition 7.4, §7.2, for
the law `μ`, the side `ℓ` and the bound `A` (`Λε` in the paper). They hold for every realization.
The independence for distant points and the stationarity follow from `local_eq` and `IsDriftLaw μ
Q`; the bound `‖𝖣h‖ ≤ A |h|` from `norm_le` and `one`. That the operators of the paper have these
properties is `Flow.Corrections.Stmt`. -/
structure IsCorrection (ℓ : ℕ) (A : ℝ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) : Prop where
  measurable : StronglyMeasurable D
  norm_le : ∀ b, ‖D b‖ ≤ A
  /-- `𝖣_z 1 = 0`. -/
  one : ∀ b, D b (LocalSpace.one ℓ) = 0
  /-- `𝖣_z` is determined by the drift in `U_z`. -/
  local_eq : ∀ b, D (Drift.cut (openSquare 0 ℓ) b) = D b
  /-- The symmetries of the square act on the drift and on the functions. -/
  symm : ∀ O : Plane ≃ₗᵢ[ℝ] Plane, IsSquareSymm O → ∀ b, CommutesWith O (D b) (D (Drift.conj O b))

/-- What Section 7 uses about the mean `T = 𝔼[𝖣_0]`, §7.2: `𝖣̄ = ∑_z 𝔼[𝖣_z]` is given by the
operator `T` at each point of `ℤ²`. For `T = ∫ D ∂μ` this is `Flow.MeanCorrection.Stmt`. -/
structure IsMeanCorrection (ℓ : ℕ) (A : ℝ) (T : LocalSpace ℓ →L[ℝ] SourceSpace) : Prop where
  norm_le : ‖T‖ ≤ A
  one : T (LocalSpace.one ℓ) = 0
  symm : ∀ O : Plane ≃ₗᵢ[ℝ] Plane, IsSquareSymm O → CommutesWith O T T

/-- The correction `𝖣_z`, `z ∈ ℤ²`. -/
noncomputable def correctionAt {ℓ : ℕ} (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (b : Drift)
    (z : Fin 2 → ℤ) : LocalSpace ℓ →L[ℝ] SourceSpace :=
  D (Drift.shift (latticePoint z) b)

/-- The centred correction `𝖣'_z = 𝖣_z - 𝔼[𝖣_z]`, §7.2. -/
noncomputable def centredAt {ℓ : ℕ} (μ : Measure Drift)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (b : Drift) (z : Fin 2 → ℤ) :
    LocalSpace ℓ →L[ℝ] SourceSpace :=
  correctionAt D b z - ∫ d, D d ∂μ

/-! ### Bonds -/

/-- The bond of `(1-γ𝖧)⁻¹ = 1 + γG`, §7.6, where `G = (θ-σΔ)⁻¹` has the kernel `σ⁻¹ yukawa (θ/σ)`.
This determines `R` (`Flow.SpaceBasic.Stmt`), and `R` exists (`Flow.FreeBond.Stmt`). -/
def IsFreeBond (σ K : ℝ) (ℓ : ℕ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) : Prop :=
  ∀ x u, (R x u).fn =ᵐ[volume.restrict (openSquare 0 ℓ)] fun y =>
    u.fn (y + latticePoint x) + (1 - (K ^ 2)⁻¹) *
      ∫ y', σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) (y + latticePoint x - y') * u.fn y'

/-- The first two bounds of Lemma 7.6 (i) for a bond, with the constant `B`: for a source of norm
one the norm is at most `B e^{-κ|x|/M}` and the distance from the constants at most `B
e^{-κ|x|/M}/(1+|x|)`. We use it with `M = K + ℓ`, see. -/
structure IsBond (B κ M : ℝ) {ℓ : ℝ} (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) : Prop where
  norm_le : ∀ x, ‖R x‖ ≤ B * Bg.weight 0 κ M x
  osc_le : ∀ x u, (R x u).osc ≤ B * Bg.weight 1 κ M x * ‖u‖

/-- The terms of the Neumann series `𝖱̄ = ∑_m (γ R° 𝖣̄)^m R°` as bonds; the sum over `y ∈ ℤ²` is the
composition. -/
noncomputable def bornBond {ℓ : ℝ} (γ : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace) : ℕ → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ
  | 0, x => R x
  | m + 1, x => γ • ∑' y, ((R (x - y)).comp T).comp (bornBond γ R T m y)

/-- The mean resolvent `𝖱̄ = (1 - γ𝖧 - γ𝖣̄)⁻¹`, §7.3, as a bond; `R` is the free bond and
`T = 𝔼[𝖣_0]`. -/
noncomputable def meanBond {ℓ : ℝ} (γ : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace) (x : Fin 2 → ℤ) : SourceSpace →L[ℝ] LocalSpace ℓ :=
  ∑' m, bornBond γ R T m x

/-! ### The series for one realization -/

/-- The data of the function `R (γ D R)^m q`, for a bond `R`, operators `D z` and sources `q z` at
the points `z ∈ ℤ²`. -/
noncomputable def seriesTerm {ℓ : ℝ} (γ : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace) (q : (Fin 2 → ℤ) → SourceSpace) :
    ℕ → (Fin 2 → ℤ) → LocalSpace ℓ
  | 0, z => ∑' z', R (z - z') (q z')
  | m + 1, z => γ • ∑' z', R (z - z') (D z' (seriesTerm γ R D q m z'))

/-- The series (7.12), §7.4, applied to the sum of the sources `q z`: the datum at `z` of
`∑_m R (γ D R)^m q`. If `R` is the free bond and `D z = 𝖣_z`, or `R = 𝖱̄` and `D z = 𝖣'_z`, it is
`𝖱̃ q`, where `𝖱̃ = (1 - γ𝖯̃)⁻¹` and `𝖯̃ = 𝖧 + ∑_z 𝖣_z`. -/
noncomputable def seriesSum {ℓ : ℝ} (γ : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace) (q : (Fin 2 → ℤ) → SourceSpace)
    (z : Fin 2 → ℤ) : LocalSpace ℓ :=
  ∑' m, seriesTerm γ R D q m z

/-- The function `𝖱̃ 𝖣 x_i`, for the free bond `R` at the length `K`. The operators `𝖣_z` vanish on
constants, so the datum of `x_i` at `z` may be replaced by `x_i`. By (7.14), §7.4, the function
`W̃_i` is `-θ` times this. Since `𝖧 x_i = x_i`, one has `𝖯̃_θ x_i = x_i + 𝖱̃ 𝖣 x_i`. -/
noncomputable def linearField {ℓ : ℕ} (K : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (i : Fin 2) (b : Drift) (z : Fin 2 → ℤ) :
    LocalSpace ℓ :=
  seriesSum (1 - (K ^ 2)⁻¹) R (correctionAt D b)
    (fun z' => correctionAt D b z' (LocalSpace.coord ℓ i)) z

/-- The function `𝖱̃ 𝖣 |x|²`; the datum of `|x|²` at `z` is `|z|² + 2 z·x + |x|²`. Since
`𝖧 |x|² = |x|² + 4σ`, one has `𝖯̃_θ |x|² = |x|² + 4σK² + 𝖱̃ 𝖣 |x|²`. -/
noncomputable def squareField {ℓ : ℕ} (K : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (b : Drift) (z : Fin 2 → ℤ) : LocalSpace ℓ :=
  seriesSum (1 - (K ^ 2)⁻¹) R (correctionAt D b)
    (fun z' => correctionAt D b z'
      (LocalSpace.sq ℓ + ∑ i, (2 * (z' i : ℝ)) • LocalSpace.coord ℓ i)) z

/-- The modified strength `Z̃` of (7.15), §7.4. The integral over `[0,1)² × ℝ²` of the
covariance of `W̃₁` is written as a sum over the cells. -/
noncomputable def modifiedStrength {ℓ : ℕ} (μ : Measure Drift) (K : ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) : ℝ :=
  ∑' z : Fin 2 → ℤ, cov[fun b => (K ^ 2)⁻¹ * (linearField K R D 0 b 0).mean,
    fun b => (K ^ 2)⁻¹ * (linearField K R D 0 b z).mean; μ]

/-- The modified diffusivity `ã` of (7.15), §7.5: `(θ/4) 𝔼 ∫_{□_0} (𝖯̃_θ |· - x|²)(x)
dx`. With `|y - x|² = |y|² - 2x·y + |x|²` and the formulas for `𝖯̃_θ` of `linearField` and
`squareField`, the polynomial parts give `σ`. -/
noncomputable def modifiedDiffusivity {ℓ : ℕ} (μ : Measure Drift) (σ K : ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) : ℝ :=
  σ + (4 * K ^ 2)⁻¹ * ∫ b, ((squareField K R D b 0).mean -
    2 * ∑ i, (linearField K R D i b 0).moment i) ∂μ

/-! ### Functionals and polynomials with the mean resolvent -/

/-- The functional `u ↦ ⟨Ψ_0, u⟩ = θ ∫_{ℝ²} 𝖱̄u` of Lemma 7.6 (iv), §7.3. -/
noncomputable def meanFunctional {ℓ : ℝ} (K : ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (u : SourceSpace) : ℝ :=
  (K ^ 2)⁻¹ * ∑' x, (R x u).mean

/-- The functional `u ↦ θ ∫_{ℝ²} y_i 𝖱̄u(y) dy`, the first derivative of `p ↦ ⟨Ψ_p, u⟩` at `p = 0`,
up to a factor. -/
noncomputable def momentFunctional {ℓ : ℝ} (K : ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (i : Fin 2) (u : SourceSpace) : ℝ :=
  (K ^ 2)⁻¹ * ∑' x, ((x i : ℝ) * (R x u).mean + (R x u).moment i)

/-- The function `x̂_i = x_i + γ 𝖱̄ 𝖣̄ x_i` of §7.5, near `0`. Its data at the other points of
`ℤ²` differ from it by constants. -/
noncomputable def linearHat {ℓ : ℕ} (K : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace) (i : Fin 2) : LocalSpace ℓ :=
  LocalSpace.coord ℓ i + (1 - (K ^ 2)⁻¹) • ∑' z, R (-z) (T (LocalSpace.coord ℓ i))

/-- The function `|x|² + γ 𝖱̄ 𝖣̄ |x|²` near `0`. Its datum at `z` is `squareHat + 2 ∑ z_i
linearHat_i`, up to a constant. -/
noncomputable def squareHat {ℓ : ℕ} (K : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace) : LocalSpace ℓ :=
  LocalSpace.sq ℓ + (1 - (K ^ 2)⁻¹) •
    ∑' z, R (-z) (T (LocalSpace.sq ℓ + ∑ i, (2 * (z i : ℝ)) • LocalSpace.coord ℓ i))

/-! ### Chains and clusters -/

/-- The alternating product `D_0 β_0 D_1 β_1 ⋯ β_{m-1} D_m` of `m+1` operators from data to sources
and `m` operators from sources to data. -/
noncomputable def chain {ℓ : ℝ} : (m : ℕ) → (Fin (m + 1) → LocalSpace ℓ →L[ℝ] SourceSpace) →
    (Fin m → SourceSpace →L[ℝ] LocalSpace ℓ) → LocalSpace ℓ →L[ℝ] SourceSpace
  | 0, D, _ => D 0
  | m + 1, D, β => ((D 0).comp (β 0)).comp (chain m (Fin.tail D) (Fin.tail β))

/-- The chain `𝒞_𝐳 = 𝖣_{z_0} β_0 𝖣_{z_1} ⋯ β_{m-1} 𝖣_{z_m}`, §7.5, with the positions `z_0, …, z_m
∈ ℤ²` (the paper has `z_1, …, z_m`). The operator number `j` at the point `z` is `D j z`, and the
bonds `β j` may be different; a bond which "carries a dot" is a difference of two bonds here. The
value is a source at `z_0`, and the argument is a datum at `z_m`. -/
noncomputable def chainAt {ℓ : ℝ} {m : ℕ}
    (D : Fin (m + 1) → (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace)
    (β : Fin m → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (z : Fin (m + 1) → Fin 2 → ℤ) :
    LocalSpace ℓ →L[ℝ] SourceSpace :=
  chain m (fun j => D j (z j)) fun j => β j (z j.castSucc - z j.succ)

/-- The relation "distance at most `ℓ` in the maximum norm" between points of `ℤ²`, §7.5, as a
graph on the indices. Its connected components are the *clusters*. -/
def clusterGraph {ι : Type*} (ℓ : ℕ) (z : ι → Fin 2 → ℤ) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => ‖z i - z j‖ ≤ ℓ

/-- No cluster has a single element. -/
def NoIsolated {ι : Type*} (ℓ : ℕ) (z : ι → Fin 2 → ℤ) : Prop := ∀ i, ∃ j ≠ i, ‖z i - z j‖ ≤ ℓ

/-- Some cluster contains elements of both chains. -/
def IsLinked {ι ι' : Type*} (ℓ : ℕ) (z : ι → Fin 2 → ℤ) (z' : ι' → Fin 2 → ℤ) : Prop :=
  ∃ i i', ‖z i - z' i'‖ ≤ ℓ

/-- The product over the bonds of a chain of weights which depend on the length of the bond, as in
(7.16). -/
noncomputable def bondProd {m : ℕ} (w : (Fin 2 → ℤ) → ℝ) (z : Fin (m + 1) → Fin 2 → ℤ) : ℝ :=
  ∏ j : Fin m, w (z j.castSucc - z j.succ)

/-! ### The terms of the expansions of the modified quantities -/

/-- Two lengths `K ≤ K' ≤ 2K` in the range of the section, with their free bonds `R` and `R'`. -/
structure IsTwoLengths (L : ℕ) (g σ K K' : ℝ) (ℓ : ℕ) (A : ℝ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) : Prop where
  range : IsRange L g σ K ℓ A
  range' : IsRange L g σ K' ℓ A
  le : K ≤ K'
  le_two : K' ≤ 2 * K
  free : IsFreeBond σ K ℓ R
  free' : IsFreeBond σ K' ℓ R'

/-- The mean bond at the length `K` for the corrections `D` and the law `μ`; `R` is the free bond.
-/
noncomputable def lawBond {ℓ : ℕ} (μ : Measure Drift) (K : ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) :
    (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ :=
  meanBond (1 - (K ^ 2)⁻¹) R (∫ b, D b ∂μ)

/-- The derivative `∂_i G(x)` of the kernel `σ⁻¹ yukawa (θ/σ)` of `G = (θ-σΔ)⁻¹`, `θ = K⁻²`. -/
noncomputable def freeSlope (σ K : ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  (∇ (fun y => σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) y) x) i

/-- The value of a functional `Ψ` on a chain of `m+1` centred corrections with equal bonds. -/
noncomputable def chainValue {ℓ : ℕ} {m : ℕ} (μ : Measure Drift)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (Ψ : SourceSpace → ℝ) (h : LocalSpace ℓ)
    (z : Fin (m + 1) → Fin 2 → ℤ) (b : Drift) : ℝ :=
  Ψ (chainAt (fun _ => centredAt μ D b) (fun _ => R) z h)

/-- The number `Z_0` of §7.5, the sum of the covariances of the integrals of the corrections. -/
noncomputable def leadingStrength {ℓ : ℕ} (μ : Measure Drift)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) : ℝ :=
  ∑' z : Fin 2 → ℤ, ∫ b, (centredAt μ D b 0 (LocalSpace.coord ℓ 0)).integral *
    (centredAt μ D b z (LocalSpace.coord ℓ 0)).integral ∂μ

/-- The sum over the positions, with the first point of the first chain at `0`, of the covariances
of two chains with `m+1` and `m'+1` corrections, §7.6; `R` is the mean bond at `K` and `T =
𝔼[𝖣_0]`. The part `Z^{(n)}` of `Z̃` is the sum of `γ^{n-2}` times these numbers over `m + m' + 2 =
n`. -/
noncomputable def strengthTerm {ℓ : ℕ} (μ : Measure Drift) (K : ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (m m' : ℕ) : ℝ :=
  ∑' p : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ),
    cov[chainValue μ R D (meanFunctional K R) (linearHat K R (∫ b, D b ∂μ) 0)
        (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ),
      chainValue μ R D (meanFunctional K R) (linearHat K R (∫ b, D b ∂μ) 0) p.2; μ]

/-- The functional of a chain which gives the second moments: for a source `u`, given as a linear
function `S` of the datum, `⟨Ψ, S(|x|² + 2 w·x)⟩ - 2 ∑_i ⟨Ψ_i, S(x_i)⟩` with the corrected
functions; `w` is the position of the last correction. -/
noncomputable def secondMoment {ℓ : ℕ} (K : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace) (S : LocalSpace ℓ →L[ℝ] SourceSpace) (w : Fin 2 → ℤ) : ℝ :=
  meanFunctional K R (S (squareHat K R T + ∑ i, (2 * (w i : ℝ)) • linearHat K R T i)) -
    2 * ∑ i, momentFunctional K R i (S (linearHat K R T i))

/-- The number `-ΔM^{(m+1)}(0)` of §7.6: the sum over the positions of the expectations of the
second moments of single chains with `m+1` corrections. -/
noncomputable def diffusivityTerm {ℓ : ℕ} (μ : Measure Drift) (K : ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (m : ℕ) : ℝ :=
  ∑' p : Fin m → Fin 2 → ℤ, ∫ b, secondMoment K R (∫ d, D d ∂μ)
    (chainAt (fun _ => centredAt μ D b) (fun _ => R) (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ))
    ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m)) ∂μ

/-! ### Pairings -/

/-- The corrections of a chain, if the drift is `b` for the letter `A` (`false`) and an independent
copy `b'` for the letter `B` (`true`); `c` gives the letters. This is the expectation `𝔼'` of
§7.5. -/
noncomputable def pairedAt {ℓ : ℕ} {ι : Type*} (μ : Measure Drift)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (b b' : Drift) (c : ι → Bool) (j : ι)
    (z : Fin 2 → ℤ) : LocalSpace ℓ →L[ℝ] SourceSpace :=
  centredAt μ D (if c j then b' else b) z

/-- The pairings of four corrections in two chains, except `AA|BB`, §7.5: the first letter is `A`,
there are two letters `B`, and some letter occurs in both chains. -/
def IsPairing {m m' : ℕ} (c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool) : Prop :=
  c (Sum.inl 0) = false ∧ Fintype.card {i // c i = true} = 2 ∧
    ∃ i i', c (Sum.inl i) = c (Sum.inr i')

/-- The letters alternate in both chains, so that all bonds are long: the four pairings of
Figure f.pairings, `AB|AB`, `AB|BA`, `A|BAB` and `BAB|A`. Since the first letter is `A`, the last
one is `ABA|B` as a function `c`. -/
def IsLongPairing {m m' : ℕ} (c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool) : Prop :=
  IsPairing c ∧ (∀ j : Fin m, c (Sum.inl j.castSucc) ≠ c (Sum.inl j.succ)) ∧
    ∀ j : Fin m', c (Sum.inr j.castSucc) ≠ c (Sum.inr j.succ)

/-- The contribution of a pairing `c` to `strengthTerm`: the sum over the positions of
`𝔼'[⟨Ψ_0, 𝒞_𝐳[x̂₁]⟩ ⟨Ψ_0, 𝒞_𝐳'[x̂₁]⟩]`. -/
noncomputable def pairingTerm {ℓ : ℕ} (μ : Measure Drift) (K : ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) {m m' : ℕ}
    (c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool) : ℝ :=
  ∑' p : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ), ∫ b, ∫ b',
    meanFunctional K R (chainAt (pairedAt μ D b b' (c ∘ Sum.inl)) (fun _ => R)
        (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ) (linearHat K R (∫ d, D d ∂μ) 0)) *
      meanFunctional K R (chainAt (pairedAt μ D b b' (c ∘ Sum.inr)) (fun _ => R) p.2
        (linearHat K R (∫ d, D d ∂μ) 0)) ∂μ ∂μ

/-- The contribution of a pairing `c` of four corrections to `diffusivityTerm`, §7.6. -/
noncomputable def diffusivityPairing {ℓ : ℕ} (μ : Measure Drift) (K : ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (c : Fin 4 → Bool) : ℝ :=
  ∑' p : Fin 3 → Fin 2 → ℤ, ∫ b, ∫ b', secondMoment K R (∫ d, D d ∂μ)
    (chainAt (pairedAt μ D b b' c) (fun _ => R) (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ))
    (p 2) ∂μ ∂μ

end PlanarDrift
