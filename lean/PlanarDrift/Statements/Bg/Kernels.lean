module

public import PlanarDrift.Defs.Resolvent
public import PlanarDrift.Defs.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-! Background: the kernels `heat` and `yukawa` of `PlanarDrift/Defs/Resolvent.lean`. Nodes `b.heat`
(§11.1), `b.yukawa` (§5.1, §10.4), `b.s7.massive` (§7.6),
`b.conv.l1linf` (§5.1). The kernel of `(θ-σΔ)⁻¹` is `σ⁻¹ yukawa (θ/σ)`, that of `(1-r²Δ)⁻¹` is
`smoothing r`. So the statements for `yukawa θ`, with constants independent of `θ`, give all cases.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

/-! ### The heat kernel -/

/-- `b.heat`, §11.1: the kernels are positive and smooth, have integral one, form a semigroup, solve
the heat equation and converge to the identity. -/
def Bg.HeatSemigroup.Stmt : Prop :=
  (∀ t : ℝ, 0 < t → ContDiff ℝ (⊤ : ℕ∞) (heat t) ∧ (∀ x, 0 < heat t x) ∧ Integrable (heat t) ∧
    ∫ x, heat t x = 1) ∧
  (∀ s t : ℝ, 0 < s → 0 < t → ∀ x, ∫ y, heat s (x - y) * heat t y = heat (s + t) x) ∧
  (∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun s => heat s x) (Δ (heat t) x) t) ∧
  ∀ f : Plane → ℝ, Continuous f → (∃ B, ∀ x, |f x| ≤ B) → ∀ x,
    Tendsto (fun t => ∫ y, heat t (x - y) * f y) (𝓝[>] 0) (𝓝 (f x))

/-- `b.heat`, §11.1: all derivatives of the heat kernel. This is stronger than the bound
`C t^{-1-n/2} e^{-c|x|/√t}` of the paper, which has `√t` as the unit of length. Input:
the derivatives of the Gauss function, in `Proofs/Bg/Kernels/HeatDeriv.lean`, and scaling. -/
def Bg.HeatDeriv.Stmt : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ (t : ℝ) (x : Plane), 0 < t →
    ‖iteratedFDeriv ℝ n (heat t) x‖ ≤
      C * t ^ (-(1 + (n : ℝ) / 2)) * Real.exp (-(‖x‖ ^ 2 / (8 * t)))

/-! ### The kernel of `(θ-Δ)⁻¹` -/

/-- `b.yukawa`, §5.1: positive with integral `1/θ`, scaling, norms, Fourier transform. At `x = 0`
the integral which defines the kernel diverges, and its value there is zero by convention. The
constant `π/2` is the one which makes the series of `greenDensity` converge. -/
def Bg.YukawaBasic.Stmt : Prop :=
  ∀ θ : ℝ, 0 < θ → (∀ x ≠ 0, 0 < yukawa θ x) ∧ (∀ x ≠ 0, yukawa θ x = yukawa 1 (√θ • x)) ∧
    Integrable (yukawa θ) ∧ ∫ x, yukawa θ x = θ⁻¹ ∧
    Integrable (∇ (yukawa θ)) ∧ ∫ x, ‖∇ (yukawa θ) x‖ ≤ Real.pi / 2 / √θ ∧
    (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → MemLp (yukawa θ) p volume) ∧
    (∀ p : ℝ≥0∞, 1 ≤ p → p < 2 → MemLp (∇ (yukawa θ)) p volume) ∧
    ∀ q : Plane, ∫ x, yukawa θ x * Real.cos ⟪q, x⟫ = (θ + ‖q‖ ^ 2)⁻¹

/-- `b.yukawa` and `b.s7.massive`: (5.1), §5.1, the first bound of (7.19), §7.6, and the
three derivatives which Sections 9 and 10 need (§10.4), at every `θ` and for all orders. From
`Bg.HeatDeriv` by integration over `t`, since `θ t + |x|²/(8t) ≥ √θ |x| / √2`. -/
def Bg.YukawaDeriv.Stmt : Prop :=
  (∀ θ : ℝ, 0 < θ → ContDiffOn ℝ (⊤ : ℕ∞) (yukawa θ) {0}ᶜ) ∧
  (∃ C : ℝ, ∀ (θ : ℝ) (x : Plane), 0 < θ → x ≠ 0 →
    yukawa θ x ≤ C * (1 + Real.posLog (√θ * ‖x‖)⁻¹) * Real.exp (-(√θ * ‖x‖ / 2))) ∧
  ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ (θ : ℝ) (x : Plane), 0 < θ → x ≠ 0 →
    ‖iteratedFDeriv ℝ n (yukawa θ) x‖ ≤ C / ‖x‖ ^ n * Real.exp (-(√θ * ‖x‖ / 2))

/-- `b.yukawa`: the convolution with a bounded function `h` is the bounded weak solution of `θv - Δv
= h`. It is of class `C¹`, and its gradient is the convolution with `∇G`. For fields apply it to the
components. The last clause is the same fact for the kernel at one point. -/
def Bg.YukawaConv.Stmt : Prop :=
  ∀ θ : ℝ, 0 < θ →
    (∀ (h v : Plane → ℝ) (B : ℝ), AEStronglyMeasurable h volume → (∀ᵐ x, |h x| ≤ B) →
      (∀ x, v x = ∫ y, yukawa θ (x - y) * h y) →
      ContDiff ℝ 1 v ∧ (∀ x, |v x| ≤ B / θ) ∧
      (∀ x, ∇ v x = ∫ y, h y • ∇ (yukawa θ) (x - y)) ∧
      (∀ x, ‖∇ v x‖ ≤ B * (Real.pi / 2 / √θ)) ∧
      ∀ φ, IsTest univ φ → ∫ x, (θ * (v x * φ x) + ⟪∇ v x, ∇ φ x⟫) = ∫ x, h x * φ x) ∧
    ∀ φ, IsTest univ φ → ∀ x, ∫ y, yukawa θ (x - y) * (θ * φ y - Δ φ y) = φ x

/-- `b.yukawa`, §5.1: the moduli of continuity of `G` in `L²` and of `∇G` in `L¹`.
The exponents are those which the paper uses; every exponent below one would do. For large `h` the
left sides are bounded. -/
def Bg.YukawaModulus.Stmt : Prop :=
  ∃ C : ℝ, ∀ h : Plane, Integrable (fun x => (yukawa 1 (x + h) - yukawa 1 x) ^ 2) ∧
    ∫ x, (yukawa 1 (x + h) - yukawa 1 x) ^ 2 ≤ (C * ‖h‖ ^ (0.995 : ℝ)) ^ 2 ∧
    Integrable (fun x => ∇ (yukawa 1) (x + h) - ∇ (yukawa 1) x) ∧
    ∫ x, ‖∇ (yukawa 1) (x + h) - ∇ (yukawa 1) x‖ ≤ C * ‖h‖ ^ (1 / 2 : ℝ)

/-- `b.s7.massive`: the dependence on `θ`. The first clause is the square integral, `1/(4πσθ)` for
`σ⁻¹ yukawa (θ/σ)`. The second is the resolvent identity. The third is (7.18), §7.6: with
`θ = K⁻²` one has `K∂_K = -2θ∂_θ`. The last is the second bound of (7.19), §7.6, for the
differences which replace the derivatives in `docs/mean-resolvent.md`. -/
def Bg.YukawaMass.Stmt : Prop :=
  (∀ θ : ℝ, 0 < θ → Integrable (fun x => yukawa θ x ^ 2) ∧
    ∫ x, yukawa θ x ^ 2 = (4 * Real.pi * θ)⁻¹) ∧
  (∀ θ θ' : ℝ, 0 < θ → 0 < θ' → ∀ x ≠ 0,
    Integrable (fun y => yukawa θ (x - y) * yukawa θ' y) ∧
    yukawa θ x - yukawa θ' x = (θ' - θ) * ∫ y, yukawa θ (x - y) * yukawa θ' y) ∧
  (∀ θ : ℝ, 0 < θ → ∀ x ≠ 0,
    HasDerivAt (fun s => ∇ (yukawa s) x) ((yukawa θ x / 2) • x) θ) ∧
  ∃ C : ℝ, ∀ (θ θ' : ℝ) (x : Plane) (n : ℕ), 0 < θ → θ ≤ θ' → x ≠ 0 → 1 ≤ n → n ≤ 3 →
    ‖iteratedFDeriv ℝ n (fun y => yukawa θ y - yukawa θ' y) x‖ ≤
      C * (θ' - θ) * ‖x‖ ^ 2 / ‖x‖ ^ n * (1 + Real.posLog (√θ * ‖x‖)⁻¹) *
        Real.exp (-(√θ * ‖x‖ / 2))

/-- `b.conv.l1linf`, §5.1. The convolution of an integrable kernel with a bounded function is
bounded and uniformly continuous, by the continuity of the translations in `L¹`. `E` is `ℝ` or
the plane. -/
def Bg.ConvBounded.Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Plane → ℝ) (h : Plane → E) (B : ℝ),
    Integrable K → AEStronglyMeasurable h volume → (∀ᵐ x, ‖h x‖ ≤ B) →
    UniformContinuous (fun x => ∫ y, K (x - y) • h y) ∧
    ∀ x, Integrable (fun y => K (x - y) • h y) ∧ ‖∫ y, K (x - y) • h y‖ ≤ B * ∫ y, |K y|

end PlanarDrift
