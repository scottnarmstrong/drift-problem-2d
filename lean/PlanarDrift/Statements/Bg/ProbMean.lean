module

public import PlanarDrift.Defs.Sobolev
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average

/-! Background, node `b.stationary.mean`: expectations of stationary fields, §12.4 and
§12.4.

If a random field `f` is stationary under `ℤ²`, then its expectation `m(x) = 𝔼 f(x)` is a periodic
function, and `⟨f⟩` is the integral of `m` over the unit cell. The three facts are therefore about
periodic functions, without probability; they are used for the expectations of the fields of
Section 12 (Fubini, by the joint measurability of the fields). Coordinates are not scaled: the
square `I` has the side `r`, and the cells have the side one (in the paper, in units of `r`, these
are `1` and `r⁻¹`). Periodicity is asked almost everywhere for each period, because gradients are
determined only up to null sets. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- `b.stationary.mean`, averages over squares, §12.4: the average of a periodic function over
a square of side `r ≥ 1` differs from the average over a period cell by at most `C/r` times the
average of its absolute value. For a random field `f` apply it to `𝔼 f(x)`, and use `|𝔼 f(x)| ≤
𝔼|f(x)|`. Proof: the square consists of complete period cells, up to a set which is covered by `Cr`
cells. -/
def Bg.SquareMean.Stmt : Prop :=
  ∃ C : ℝ, ∀ (r : ℝ) (z : Plane) (m : Plane → ℝ), 1 ≤ r → LocallyIntegrable m volume →
    (∀ k : Fin 2 → ℤ, ∀ᵐ x, m (x + latticePoint k) = m x) →
    |(⨍ x in openSquare z r, m x) - ∫ x in unitCell, m x| ≤ C / r * ∫ x in unitCell, |m x|

/-- `b.stationary.mean`, `⟨∇·F⟩ = 0` for a stationary field `F`, §12.4: if the periodic
function `g` is the divergence of the periodic field `F` in the sense of distributions, then its
mean is zero. With `F = u eᵢ` the mean of the gradient of a periodic function is zero. Proof: test
with a cutoff function of the square of side `R`, whose gradient is at most `C/R`, and let `R → ∞`,
with `Bg.SquareMean`. -/
def Bg.MeanDivergence.Stmt : Prop :=
  ∀ (F : Plane → Plane) (g : Plane → ℝ), LocallyIntegrable F volume → LocallyIntegrable g volume →
    (∀ k : Fin 2 → ℤ, ∀ᵐ x, F (x + latticePoint k) = F x) →
    (∀ k : Fin 2 → ℤ, ∀ᵐ x, g (x + latticePoint k) = g x) →
    (∀ φ, IsTest univ φ → ∫ x, ⟪F x, ∇ φ x⟫ = -∫ x, g x * φ x) →
    ∫ x in unitCell, g x = 0

/-- `b.stationary.mean`, exchange of the two variables, §12.4: `⟨(1+𝓛)⁻¹f⟩ = ⟨ρf⟩` for
stationary `f ≥ 0`. For `H(x,y) = 𝔼[G(x,y) f(y)]` with the kernel `G` of the resolvent, the left
side below is `⟨(1+𝓛)⁻¹f⟩`, and the right side is `⟨ρf⟩`, because `∫ G(x,y) dx = ρ(y)`. Proof:
divide the inner integral into the translates of the cell, and translate `x` instead of `y`. All
integrals are in `[0,∞]`. -/
def Bg.MeanExchange.Stmt : Prop :=
  ∀ H : Plane × Plane → ℝ≥0∞, Measurable H →
    (∀ k : Fin 2 → ℤ, ∀ᵐ q ∂(volume.prod volume : Measure (Plane × Plane)),
      H (q.1 + latticePoint k, q.2 + latticePoint k) = H q) →
    ∫⁻ x in unitCell, ∫⁻ y, H (x, y) = ∫⁻ y in unitCell, ∫⁻ x, H (x, y)

end PlanarDrift
