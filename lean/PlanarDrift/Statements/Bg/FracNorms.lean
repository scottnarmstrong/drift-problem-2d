module

public import PlanarDrift.Defs.Gauge
public import PlanarDrift.Defs.Norms

/-! Background on the norms of `PlanarDrift/Defs/Norms.lean`: `b.frac.duality`, `b.frac.products`
(§6.4, §12.3), `b.divergence.square` (§12.3), `b.interior.half` (§8.2). All norms
are in units of the side of the square, so the constants do not depend on the side.

The product of a field with a Hölder continuous function, the first bound of (12.11), is
(6.12), and the bound of `negNorm` by averages over cells is (6.17); they are
statements of Section 6. Restriction to smaller squares is `b.hs.steps`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- `b.frac.duality`: the pairing of the norms of orders `-s` and `s' ≥ s`, and the averages over
cells from the norm of negative order. For one cell `V` of generation `i` the last clause gives
`|⨍_V G| ≤ C 3^{i(1+s)} ‖G‖`; this is what Section 12 needs in place of the norm of the indicator
function of `V`. Proof: homogeneity in the definition of `negNorm`; the test field `G_i`, whose norm
of order `s` is at most `C 3^{is} ‖G_i‖`. -/
def Bg.FracDuality.Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    ∀ s : ℝ, 0 < s → s < 1 / 2 → ∃ C : ℝ, ∀ (z : Plane) (l : ℝ) (G : Plane → E), 0 < l →
      MemLp G 2 (volume.restrict (openSquare z l)) →
      (∀ (s' : ℝ) (Ψ : Plane → E), s ≤ s' → MemLp Ψ 2 (volume.restrict (openSquare z l)) →
        posNorm s' z l Ψ ≠ ∞ →
        ENNReal.ofReal |⨍ x in openSquare z l, ⟪G x, Ψ x⟫| ≤ negNorm s z l G * posNorm s' z l Ψ) ∧
      ∀ i : ℕ, avgNorm 2 z l (cellMean z l i G) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (s * i)) * negNorm s z l G

/-- `b.frac.products`, the embeddings: a field of order `s` is in `L^q` for `q < 2/(1-s)`, which is
`20/9` for `s = 1/10` (§6.4; the endpoint is not needed), and a function of order `1-s` is in `L^q`
for `q < 2/s`, which is `20` for `s = 1/10`.

Proof: the difference of the averages of the generations `j` and `j+1` is constant on cells, so that
its norm in `L^q` is at most `3^{(j+1)(1-2/q)}` times that in `L²`; sum over `j`. For the second
bound `Bg.MultiscalePoincare` and `Bg.FracDuality` give the rate `3^{-(1-s)j}`. -/
def Bg.FracLp.Stmt : Prop :=
  ∀ s q : ℝ, 0 < s → s < 1 / 2 → 2 ≤ q → ∃ C : ℝ, ∀ (z : Plane) (l : ℝ), 0 < l →
    (q < 2 / (1 - s) → ∀ Ψ : Plane → Plane, MemLp Ψ 2 (volume.restrict (openSquare z l)) →
      avgNorm (ENNReal.ofReal q) z l Ψ ≤ ENNReal.ofReal C * posNorm s z l Ψ) ∧
    (q < 2 / s → ∀ (f : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z l) f p →
      avgNorm (ENNReal.ofReal q) z l f ≤ ENNReal.ofReal C * funNorm s z l f p)

/-- `b.frac.products`, the second bound of (12.11), §12.3: the product of two functions of
order `9/10` is of order `1/10`. Proof: on the cells of generation `i` write `f₁f₂ - (f₁)_i(f₂)_i =
(f₁-(f₁)_i) f₂ + (f₁)_i (f₂-(f₂)_i)` and use the bounds in `L⁴` of `Bg.FracLp` with their rate
`3^{-2i/5}`. -/
def Bg.FracMul.Stmt : Prop :=
  ∃ C : ℝ, ∀ (z : Plane) (l : ℝ) (f₁ f₂ : Plane → ℝ) (p₁ p₂ : Plane → Plane), 0 < l →
    IsH1 (openSquare z l) f₁ p₁ → IsH1 (openSquare z l) f₂ p₂ →
    posNorm (1 / 10) z l (fun x => f₁ x * f₂ x) ≤
      ENNReal.ofReal C * funNorm (1 / 10) z l f₁ p₁ * funNorm (1 / 10) z l f₂ p₂

/-- `b.divergence.square`: the averages of `∇·e` and `curl e` over a square from the oscillation of
`e` on the boundary, by the divergence theorem. The user applies it to the residual, which is of
class `C¹`, on squares and on their cells. -/
def Bg.DivergenceMean.Stmt : Prop :=
  ∀ (e : Plane → Plane) (z a : Plane) (l M : ℝ), ContDiff ℝ 1 e → 0 < l →
    (∀ x ∈ frontier (openSquare z l), ‖e x - a‖ ≤ M) →
    |⨍ x in openSquare z l, divergence e x| ≤ 4 * M / l ∧
      |⨍ x in openSquare z l, curl e x| ≤ 4 * M / l

/-- `b.divergence.square`: the norm of order `-s` of `∇·e` and `curl e` from the norm of `e` in
`C^α`, for `α > 1 - s`. From `Bg.DivergenceMean` in the cells and (6.17).

For `α = 1 - s`, in particular for `α = 9/10` and `s = 1/10`, the bound is false: the series over
the generations diverges. Where the residual is known in `C^{9/10}` only, as in (12.10), use `s
= 1/9`, or integrate by parts and use the norm of `e` of order `1/10`. -/
def Bg.DivergenceNorm.Stmt : Prop :=
  ∀ s α : ℝ, 0 < s → s < 1 / 2 → 1 - s < α → α < 1 → ∃ C : ℝ,
    ∀ (e : Plane → Plane) (z : Plane) (l : ℝ), ContDiff ℝ 1 e → 0 < l →
      negNorm s z l (divergence e) ≤ ENNReal.ofReal (C / l) * holderNorm α z l e ∧
      negNorm s z l (curl e) ≤ ENNReal.ofReal (C / l) * holderNorm α z l e

/-- `b.interior.half`, §8.2 in the interior: the gradient of a solution of `-Δw = g` with `g ∈
L²` in a square is bounded in the norm of order `s < 1/2` of the concentric square of half the side.
Proof: `Bg.TranslationCore` for all directions bounds the increments of the gradient by `C
|h|^{1/2}`. No second derivatives are needed. -/
def Bg.InteriorHalf.Stmt : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 2 → ∃ C : ℝ, ∀ (z : Plane) (l : ℝ) (g w : Plane → ℝ)
    (r : Plane → Plane), 0 < l → MemLp g 2 (volume.restrict (openSquare z (2 * l))) →
    IsH1 (openSquare z (2 * l)) w r →
    (∀ φ, IsTest (openSquare z (2 * l)) φ →
      ∫ x in openSquare z (2 * l), ⟪r x, ∇ φ x⟫ = ∫ x in openSquare z (2 * l), g x * φ x) →
    posNorm s z l r ≤ ENNReal.ofReal C *
      (avgNorm 2 z (2 * l) r + ENNReal.ofReal l * avgNorm 2 z (2 * l) g)

end PlanarDrift
