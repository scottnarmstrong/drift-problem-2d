module

public import PlanarDrift.Defs.Norms

/-! Fractional norms on squares, first part: the norms `P_s`, `N_s` of `PlanarDrift/Defs/Norms.lean`
for different squares and different exponents. Nodes `b.hs.steps`, (6.16), `u.TK.weaknorms`,
(6.17) (§6.1, §6.3). The facts on triadic partitions are in
`Statements/Bg/Triadic.lean`; the embedding in `L^p` and the pairing of `P` and `N` in
`Statements/Bg/FracNorms.lean`.

All statements hold for squares of every side, since the norms are taken in units of the side. The
constants depend on the exponent `s ∈ (0, 1/2)` only. `E` is `ℝ` or the plane. If `Ψ` is not square
integrable, or not measurable, then `P_s(Ψ) = ∞`; so no such hypothesis is needed for `P_s` on the
right side. Proofs by hand:; `Ψ_i` stands for `cellMean z l i Ψ`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- `b.hs.steps`, the change of the square, §6.1 and §6.3: "if `s < 1/2`, then the extension by
zero is bounded", with squares of comparable sides in arbitrary position. For `□' ⊇ □` it is the
extension by zero, for `□' ⊆ □` the restriction (in `□` the indicator function is one), for `P_s`
and for `N_s`.

Proof: `Ψ` is the sum of `Ψ_0` and the differences `D_j = Ψ_{j+1} - Ψ_j`. Extended by zero, `D_j` is
constant on the cells of side `3^{-j-1} l`, and its distance in `L²(□')` from its averages on the
cells of side `h` of the other grid is at most `C min(1, (h 3^j / l)^{1/2}) ‖D_j‖`. Then Schur's
test. The part for `N_s` follows by duality, `Norms.pairing_le`; the integral of `1_□ G · Φ` over
`□'` is that of `G · 1_□' Φ` over `□`, so no hypothesis on `G` is needed. Input: `Bg.Cells`,
`Bg.CellMean`. -/
def TK.GridChange.Stmt : Prop :=
  ∀ s m : ℝ, 0 < s → s < 1 / 2 → 1 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (z z' : Plane) (l l' : ℝ), 0 < l → 0 < l' → l ≤ m * l' → l' ≤ m * l → ∀ Ψ : Plane → E,
      posNorm s z' l' ((openSquare z l).indicator Ψ) ≤ ENNReal.ofReal C * posNorm s z l Ψ ∧
      negNorm s z' l' ((openSquare z l).indicator Ψ) ≤ ENNReal.ofReal C * negNorm s z l Ψ

/-- (6.16), §6.3, for a subsquare of any side `t` and in any position. In the paper
`l = 1`: the seminorm on the left, in units of `t` and with the factor `t` of the field in the
equation, is at most `C t^s` times the seminorm in the original units. The average of `g` over the
subsquare can be subtracted on the left, because the seminorm does not see constants, and it
controls the norm of the difference. Proof: as for `TK.GridChange`, with the cells of side
`t 3^{-i}`. -/
def TK.Scaling.Stmt : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 2 → ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (z z' : Plane) (l t : ℝ), 0 < l → 0 < t → openSquare z' t ⊆ openSquare z l →
      ∀ g : Plane → E, ENNReal.ofReal t * fracSemi s z' t g ≤
        ENNReal.ofReal (C * l * (t / l) ^ s) * fracSemi s z l g

/-- (6.16), §6.3: the sum of the squares of the seminorms over the cells of generation `i`.
The average of the `9^i` terms is at most `9^{-si}` times the square of the seminorm in the square.
Proof: the averages on the cells of a cell are those of a later generation, so the left side is a
part of the series on the right. -/
def TK.CellSum.Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : ℝ) (z : Plane) (l : ℝ), 0 < l → ∀ (i : ℕ) (g : Plane → E),
    ∑ k : Fin 2 → Fin (3 ^ i), fracSq s (subCentre z l (3 ^ i) k) (l / 3 ^ i) g ≤
      ENNReal.ofReal ((9 : ℝ) ^ ((1 - s) * i)) * fracSq s z l g

/-- `b.hs.steps`, the cut-off: the function `g_i`, which is constant on the cells of generation `i`,
is approximated by a test function whose gradient is of order `(t 3^{-i} l)^{-1}` and which differs
from `g_i` only within distance `t 3^{-i} l` of the boundaries of the cells. It replaces the
interpolation between `L²` and `H¹`. For fields apply it to the components. Input: `Bg.Cutoff`, one
cutoff function in each cell. -/
def TK.StepCutoff.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (i : ℕ) (t : ℝ), 0 < t → t ≤ 1 →
    ∀ g : Plane → ℝ, MemLp g 2 (volume.restrict (openSquare z l)) →
    ∃ φ : Plane → ℝ, IsTest (openSquare z l) φ ∧
      avgNorm 2 z l (fun x => cellMean z l i g x - φ x) ≤
        ENNReal.ofReal (C * √t) * avgNorm 2 z l g ∧
      avgNorm 2 z l (∇ φ) ≤ ENNReal.ofReal (C / (√t * l) * 3 ^ i) * avgNorm 2 z l g

/-- (6.17), §6.3: a weak norm is bounded by the averages over all cells. Proof: as in
the paper, `⨍ G · Ψ = ⨍ G_0 · Ψ_0 + ∑ ⨍ G_{i+1} · (Ψ_{i+1} - Ψ_i)`, and
`‖Ψ - Ψ_i‖ ≤ 3^{-si} P_s(Ψ)`. Input: `Bg.CellMean` (`Ψ_i → Ψ` in `L²`). The converse for one
generation is in `Bg.FracDuality`. -/
def TK.Averages.Stmt : Prop :=
  ∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (z : Plane) (l : ℝ), 0 < l → ∀ G : Plane → E, MemLp G 2 (volume.restrict (openSquare z l)) →
      negNorm s z l G ≤ ENNReal.ofReal C *
        ∑' i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s * i))) * avgNorm 2 z l (cellMean z l i G)

/-- The norm of `G_i`: the average over the `9^i` cells of the squares of the averages, the inner
sum in (6.17), §6.3. It is stated for the use of `TK.Averages`. -/
def TK.CellMeanNorm.Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (z : Plane) (l : ℝ), 0 < l → ∀ (i : ℕ) (G : Plane → E),
    avgNorm 2 z l (cellMean z l i G) ^ 2 =
      ENNReal.ofReal ((9 : ℝ) ^ i)⁻¹ * ∑ k, ‖⨍ x in cell z l i k, G x‖ₑ ^ 2

/-- `u.TK.weaknorms`: sufficient conditions for a bound of `P_s`. (i) The distances from the
averages decay with a larger exponent `t`. (ii) `Ψ` is Hölder continuous with an exponent `α > s`;
this is used for the residual, whose norms are those of `C^{1/8}` and `C^{.99}`. -/
def TK.PosOfDecay.Stmt : Prop :=
  ∀ s t : ℝ, 0 < s → s < t → t ≤ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (z : Plane) (l : ℝ), 0 < l → ∀ Ψ : Plane → E,
      (∀ B : ℝ, (∀ i : ℕ, avgNorm 2 z l (fun x => Ψ x - cellMean z l i Ψ x) ≤
          ENNReal.ofReal (B * 3 ^ (-(t * i)))) → fracSemi s z l Ψ ≤ ENNReal.ofReal (C * B)) ∧
      posNorm s z l Ψ ≤ ENNReal.ofReal C * holderNorm t z l Ψ

end PlanarDrift
