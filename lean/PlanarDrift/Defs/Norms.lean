module

public import PlanarDrift.Defs.Sobolev
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Average

/-! Norms on squares: normalized `L^p` norms (§1.8), triadic averages (§6.3), the norms which
replace those of `H^s`, `H^{-s}`, `H^{1-s}` and `H^{-(1-s)}` for `0 < s < 1/2` (§3.3, §6.1,
`docs/design.md`, D4), and the normalized Hölder norm (§3.4).

**Units.** All norms on the square with centre `z` and side `l > 0` are taken in units of `l`: the
integrals are averages, and each derivative carries a factor `l`. So every norm of a field on the
square is the same norm of `x ↦ f (z + l x)` on the unit square with centre `0`, and for `l = 1` the
averages are integrals. The paper has the same convention wherever it matters ("in units in which
`V` has side one", §3.3, §6.3, §6.4). For the sides between `1/10` and `3` in Section 6 it does
not matter: the norms change by constants only (§6.3).

**Values** are in `[0,∞]`. The averages in `cellMean` and `negNorm` are Bochner integrals, and they
are the averages of the paper for fields in `L²` of the square. Statements which read a norm of `G`
have `G ∈ L²`, as a hypothesis or as a consequence of their hypotheses.

`subCentre`, `cell` and `cellMean` are the definitions of an earlier project (`Defs/Square.lean`,
`Defs/Cells.lean`; same authors, private repository), without a change. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-! ### Triadic partitions and averages -/

/-- The centres of the `N²` squares of side `l / N` into which the square with centre `z` and side
`l` is divided. -/
noncomputable def subCentre (z : Plane) (l : ℝ) (N : ℕ) (k : Fin 2 → Fin N) : Plane :=
  WithLp.toLp 2 fun i => z i - l / 2 + l / N * ((k i : ℝ) + 1 / 2)

/-- The `9^i` squares of side `3^{-i} l` which partition the square with centre `z` and side `l`, up
to a null set (§3.3, §6.3): the squares of generation `i`, or cells. -/
noncomputable def cell (z : Plane) (l : ℝ) (i : ℕ) (k : Fin 2 → Fin (3 ^ i)) : Set Plane :=
  openSquare (subCentre z l (3 ^ i) k) (l / 3 ^ i)

variable {E : Type*} [NormedAddCommGroup E]

/-- `G_i` of §6.3: on each cell of generation `i` the average of `G` over the cell. It is zero
outside the square and on the lines between the cells. -/
noncomputable def cellMean [NormedSpace ℝ E] (z : Plane) (l : ℝ) (i : ℕ) (G : Plane → E)
    (x : Plane) : E :=
  ∑ k, (cell z l i k).indicator (fun _ => ⨍ y in cell z l i k, G y) x

/-! ### Normalized norms -/

/-- Lebesgue measure on the square with centre `z` and side `l`, divided by the area. -/
noncomputable def squareMeasure (z : Plane) (l : ℝ) : Measure Plane :=
  (volume (openSquare z l))⁻¹ • volume.restrict (openSquare z l)

/-- The normalized norm `‖f‖_{L^p(□)} = (⨍_□ |f|^p)^{1/p}`, §1.8. -/
noncomputable def avgNorm (p : ℝ≥0∞) (z : Plane) (l : ℝ) (f : Plane → E) : ℝ≥0∞ :=
  eLpNorm f p (squareMeasure z l)

/-- The normalized Hölder norm `sup |f| + l^α sup |f(x) - f(y)| / |x - y|^α` on the square with
centre `z` and side `l`, §3.4, for `0 < α < 1`. The pairs `x = y` contribute `0 / 0 = 0`. -/
noncomputable def holderNorm (α : ℝ) (z : Plane) (l : ℝ) (f : Plane → E) : ℝ≥0∞ :=
  (⨆ x ∈ openSquare z l, ‖f x‖ₑ) + ENNReal.ofReal (l ^ α) *
    ⨆ x ∈ openSquare z l, ⨆ y ∈ openSquare z l, ‖f x - f y‖ₑ / ‖x - y‖ₑ ^ α

/-! ### Fractional norms, `0 < s < 1/2` -/

/-- The square `∑_i 3^{2si} ⨍_□ |Ψ - Ψ_i|²` of the seminorm of `H^s(□)`. -/
noncomputable def fracSq [NormedSpace ℝ E] (s : ℝ) (z : Plane) (l : ℝ) (Ψ : Plane → E) : ℝ≥0∞ :=
  ∑' i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) *
    avgNorm 2 z l (fun x => Ψ x - cellMean z l i Ψ x) ^ 2

/-- The seminorm `[Ψ]_{H^s(□)}` of a field, §6.1, in units of the side. -/
noncomputable def fracSemi [NormedSpace ℝ E] (s : ℝ) (z : Plane) (l : ℝ) (Ψ : Plane → E) : ℝ≥0∞ :=
  fracSq s z l Ψ ^ (1 / 2 : ℝ)

/-- The norm `P_s` of `H^s(□)` of a field, in units of the side. -/
noncomputable def posNorm [NormedSpace ℝ E] (s : ℝ) (z : Plane) (l : ℝ) (Ψ : Plane → E) : ℝ≥0∞ :=
  (avgNorm 2 z l Ψ ^ 2 + fracSq s z l Ψ) ^ (1 / 2 : ℝ)

/-- The norm `N_s` of `H^{-s}(□)` of a field `G ∈ L²(□)`, in units of the side: the supremum of the
averages of `G · Ψ` over the fields `Ψ` with `P_s(Ψ) ≤ 1`. No condition at the boundary is needed,
since `s < 1/2` (§3.3). -/
noncomputable def negNorm [InnerProductSpace ℝ E] (s : ℝ) (z : Plane) (l : ℝ) (G : Plane → E) :
    ℝ≥0∞ :=
  ⨆ (Ψ : Plane → E) (_ : MemLp Ψ 2 (volume.restrict (openSquare z l))) (_ : posNorm s z l Ψ ≤ 1),
    ENNReal.ofReal (⨍ x in openSquare z l, ⟪G x, Ψ x⟫)

/-- The norm of `H^{1-s}(□)` of a function `f ∈ H¹(□)` with the gradient `p`, in units of the side:
`‖f‖ + N_s(∇f)`. For `s = 1/10`, `1/9`, `1/4` it is the norm of `H^{9/10}`, `H^{8/9}`, `H^{3/4}`. -/
noncomputable def funNorm (s : ℝ) (z : Plane) (l : ℝ) (f : Plane → ℝ) (p : Plane → Plane) : ℝ≥0∞ :=
  avgNorm 2 z l f + ENNReal.ofReal l * negNorm s z l p

/-- The norm of `H^{-(1-s)}(□)`, the dual space of `H^{1-s}_0(□)` (§3.3), of a functional `L` on
`H¹₀(□)`; `L φ r` is its value at the function `φ` with the gradient `r`. -/
noncomputable def sourceNorm (s : ℝ) (z : Plane) (l : ℝ)
    (L : (Plane → ℝ) → (Plane → Plane) → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : Plane → ℝ) (r : Plane → Plane) (_ : IsH10 (openSquare z l) φ r)
    (_ : funNorm s z l φ r ≤ 1), ENNReal.ofReal (L φ r)

/-- The norm of `∇·F` in `H^{-(1-s)}(□)` for a field `F ∈ L²(□)`. For `F = 𝐦∇v` and `s = 1/10` it is
the number `Y` of §6.3. The integral is not an average: in units of the side `l` the field `F` is
replaced by `l F(l ·)` (§6.3), and in two dimensions `∫_□ F · ∇φ` does not change. -/
noncomputable def divNorm (s : ℝ) (z : Plane) (l : ℝ) (F : Plane → Plane) : ℝ≥0∞ :=
  sourceNorm s z l fun _ r => ∫ x in openSquare z l, ⟪F x, r x⟫

end PlanarDrift
