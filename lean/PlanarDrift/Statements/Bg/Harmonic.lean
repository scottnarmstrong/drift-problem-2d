module

public import PlanarDrift.Defs.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Background on the Laplacian: `b.square.h2` (Lemma 6.3 (ii)), `b.harmonic.interior` and
`b.helmholtz.interior` (§6.5), `b.harmonic.mean` and `b.maxprinciple` (§11.3, §12.3),
`b.torus.poisson` (§5.1), `b.green.square` (§8.4), `b.fourier.circle` (§8.5). -/

@[expose] public section

open MeasureTheory Set
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

/-- `b.square.h2`. The solution of `-Δy = F ∈ L²` in a square with zero boundary values is in `H²`.
The bound does not depend on the side. Source: `cubeDirichletDivergenceH2CompetitorRegularity` of
CoarseGraining, or odd reflections and difference quotients. -/
def Bg.SquareH2.Stmt : Prop :=
  ∃ C : ℝ, ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (F y : Plane → ℝ) (r : Plane → Plane),
    MemLp F 2 (volume.restrict (openSquare z l)) → IsH10 (openSquare z l) y r →
    (∀ φ, IsTest (openSquare z l) φ →
      ∫ x in openSquare z l, ⟪r x, ∇ φ x⟫ = ∫ x in openSquare z l, F x * φ x) →
    ∃ H : Fin 2 → Plane → Plane, IsH2 (openSquare z l) y r H ∧
      ∑ i, ∫ x in openSquare z l, ‖H i x‖ ^ 2 ≤ C * ∫ x in openSquare z l, F x ^ 2

/-- `b.harmonic.interior` and `b.helmholtz.interior`, one statement. A weak solution of `Δu = μu` in
an open set is smooth, and at distance `t` from the complement its derivatives of order `n` are at
most `C t^{-1-n}` times its norm in `L²`, if `|μ| t²` is bounded. For harmonic functions `μ = 0`;
for the equation `-σΔf = c₃f` of §6.5 `μ = -c₃/σ`. A function `u ∈ H¹` with the gradient `p` and `∫
p·∇φ = -μ ∫ uφ` satisfies the hypothesis, by the definition of `IsH1`.

Proof: `uζ` is the convolution of a kernel with a smooth function near `x`, or mollification and
`Bg.CircleMean`. An earlier project has the smoothness for `u ∈ H¹`. -/
def Bg.InteriorDerivatives.Stmt : Prop :=
  ∀ A : ℝ, ∃ C : ℕ → ℝ, ∀ (U : Set Plane) (μ : ℝ) (u : Plane → ℝ), IsOpen U →
    MemLp u 2 (volume.restrict U) → (∀ φ, IsTest U φ → ∫ x in U, u x * (Δ φ x - μ * φ x) = 0) →
    ∃ v : Plane → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v U ∧ v =ᵐ[volume.restrict U] u ∧
      (∀ x ∈ U, Δ v x = μ * v x) ∧
      ∀ (n : ℕ) (x : Plane) (t : ℝ), 0 < t → Metric.ball x t ⊆ U → |μ| * t ^ 2 ≤ A →
        ‖iteratedFDeriv ℝ n v x‖ ≤ C n / t ^ (n + 1) * √(∫ y in Metric.ball x t, u y ^ 2)

/-- `b.harmonic.mean` with a term of order zero, §11.3, and `b.maxprinciple`. For a solution of
`Δv = μv` the average over the circle of radius `s` with centre `y` is `I(s) v(y)` with `I(s) =
I₀(√μ s) = ∑ₙ (μs²/4)ⁿ/(n!)²`; the statement is integrated against a radial weight `w`.

For `μ = 0` it is the mean value property (§12.3), as `I = 1`. For `μ ≥ 0` one has `I(s) ≥ 1 +
μs²/4`. So with `w/I` in the place of `w` it gives the function `Φ` of §11.3 and its mass `≤ 1 -
2c`; this replaces the maximum principle for `Δ - 1` in a disk. Proof: the circular mean `m(s)`
satisfies `(s m')' = μ s m`, `m(0) = v(y)`; iterate the integral equation. -/
def Bg.CircleMean.Stmt : Prop :=
  ∀ (U : Set Plane) (μ : ℝ) (v : Plane → ℝ) (y : Plane) (R : ℝ) (w : ℝ → ℝ), IsOpen U →
    ContDiffOn ℝ 2 v U → (∀ x ∈ U, Δ v x = μ * v x) → Metric.closedBall y R ⊆ U →
    (∀ s, R < s → w s = 0) → Integrable (fun x : Plane => w ‖x - y‖) →
    ∫ x, w ‖x - y‖ * v x =
      v y * ∫ x, w ‖x - y‖ * ∑' n : ℕ, (μ * ‖x - y‖ ^ 2 / 4) ^ n / (n.factorial : ℝ) ^ 2

/-- `b.torus.poisson`, §5.1: a bounded `ℤ²`-periodic function with mean zero is `ΔM` with a
periodic function `M` of class `C¹`, bounded with its gradient. For a field apply it to the
components. Proof without Fourier series: `M = -∑_{n≥1} Tⁿf` with `T = (1-Δ)⁻¹`, a contraction on
the bounded periodic functions with mean zero, and `Bg.YukawaConv`. -/
def Bg.PeriodicPoisson.Stmt : Prop :=
  ∃ C : ℝ, ∀ (f : Plane → ℝ) (B : ℝ), Measurable f → (∀ x, |f x| ≤ B) →
    (∀ x (k : Fin 2 → ℤ), f (x + latticePoint k) = f x) → ∫ x in unitCell, f x = 0 →
    ∃ M : Plane → ℝ, ContDiff ℝ 1 M ∧ (∀ x (k : Fin 2 → ℤ), M (x + latticePoint k) = M x) ∧
      (∀ x, |M x| ≤ C * B ∧ ‖∇ M x‖ ≤ C * B) ∧
      ∀ φ, IsTest univ φ → ∫ x, ⟪∇ M x, ∇ φ x⟫ = -∫ x, f x * φ x

/-- `b.green.square`, §8.4: the Green function of a square is bounded from below in the concentric
square of `3/4` of its side. The right side is the functional `φ ↦ ∫ G·∇φ`, which is a measure if it
is not negative for `φ ≥ 0`. In place of the measure of the smaller square there is the value at any
test function `χ ≤ 1` supported in it. For `-σΔ` divide by `σ`.

Proof by duality: for bounded `g ≥ 0` supported in the smaller square, the solution `y` of
`-Δy = g` is at least `c ∫g` there, by comparison with an explicit function. -/
def Bg.GreenSquare.Stmt : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (G r : Plane → Plane) (y : Plane → ℝ),
    MemLp G 2 (volume.restrict (openSquare z l)) → IsH10 (openSquare z l) y r →
    (∀ φ, IsTest (openSquare z l) φ → (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x in openSquare z l, ⟪G x, ∇ φ x⟫) →
    (∀ φ, IsTest (openSquare z l) φ →
      ∫ x in openSquare z l, ⟪r x, ∇ φ x⟫ = ∫ x in openSquare z l, ⟪G x, ∇ φ x⟫) →
    ∀ χ, IsTest (openSquare z (3 / 4 * l)) χ → (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      ∀ᵐ x ∂volume.restrict (openSquare z (3 / 4 * l)),
        c * ∫ x' in openSquare z l, ⟪G x', ∇ χ x'⟫ ≤ y x

/-- `b.fourier.circle`, §8.5. A nonnegative function on the annulus `{1/N < |y| < N}` which is
almost harmonic, and whose averages against `ψ` and `ψ₂ = ψ(·/2)/4` are almost one, is close to one
on the unit circle; if it is almost harmonic in the disk `{|y| < N}`, then in the unit disk. The
statement is quantitative, so that no compactness argument is needed.

Proof: the zeroth Fourier coefficient on the circle of radius `eˣ` satisfies `m'' = O(ε)`, hence `m
= 1 + O(ε)`. The others are at most `m` in absolute value and satisfy `y'' = j²y + O(ε)`; the
maximum principle for this equation gives `1/cosh(j log N) + O(ε/j²)` at `x = 0`. For the disk use
the maximum principle for `h ± ε|y|²/4`. -/
def Bg.FourierCircle.Stmt : Prop :=
  ∀ (N : ℝ) (ψ : Plane → ℝ), 8 ≤ N → IsTest {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1} ψ → (∀ x, 0 ≤ ψ x) →
    (∀ x y, ‖x‖ = ‖y‖ → ψ x = ψ y) → ∫ x, ψ x = 1 →
    ∃ C : ℝ, ∀ (ε : ℝ) (h : Plane → ℝ), 0 ≤ ε →
      |(∫ x, h x * ψ x) - 1| ≤ ε → |(∫ x, h x * (ψ ((2 : ℝ)⁻¹ • x) / 4)) - 1| ≤ ε →
      (ContDiffOn ℝ 2 h {x | 1 / N < ‖x‖ ∧ ‖x‖ < N} →
        (∀ x, 1 / N < ‖x‖ → ‖x‖ < N → 0 ≤ h x ∧ |Δ h x| ≤ ε) →
        ∀ x, ‖x‖ = 1 → |h x - 1| ≤ 4 / (N - 1) + C * ε) ∧
      (ContDiffOn ℝ 2 h (Metric.ball 0 N) → (∀ x, ‖x‖ < N → 0 ≤ h x ∧ |Δ h x| ≤ ε) →
        ∀ x, ‖x‖ ≤ 1 → |h x - 1| ≤ 4 / (N - 1) + C * ε)

end PlanarDrift
