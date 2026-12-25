module

public import PlanarDrift.Defs.Sobolev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Background: functions near the boundary of a Lipschitz domain, `b.lip.layer`, `b.lip.h1layer`,
`b.lip.weighted` (§8.2, §§8.2–8.3). They replace the bounds in fractional spaces on Lipschitz
domains (`docs/design.md`, D6). The constants depend on the domain. For large `t` the statements are
the global bounds. In a chart all proofs use one translation in the direction of the graph. -/

@[expose] public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift

/-- `b.lip.layer` (`s = 0`) and the second part of `b.lip.weighted` (`s = 1/24`). The solution `w`
of `-Δw = g dist^{-s}` with zero boundary values has the energy `C t^{1-s/2} ∫ g² dist^{-s}` in the
layer of width `t` at the boundary. For `s = 0` this is the bound `C t ∫ g²` which replaces the
bound for `∇ψ` in `H^{1/10}(U)`, §8.2.

Proof: `Bg.TranslationCore` in each chart, with `R ≤ C t^{-s/2} (∫ g² dist^{-s})^{1/2} ‖∇w‖`, and
finitely many charts. For the bound of `R` use `Bg.LipH10Layer` for the increment of `w`. The
proof is in `Proofs/Bg/Lipschitz/Layer.lean`. -/
def Bg.LipLayer.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → ∀ s : ℝ, 0 ≤ s → s < 1 → ∃ C : ℝ,
    ∀ (g w : Plane → ℝ) (r : Plane → Plane), AEStronglyMeasurable g (volume.restrict U) →
    IntegrableOn (fun x => g x ^ 2 * Metric.infDist x Uᶜ ^ (-s)) U → IsH10 U w r →
    (∀ φ, IsTest U φ →
      ∫ x in U, ⟪r x, ∇ φ x⟫ = ∫ x in U, g x * Metric.infDist x Uᶜ ^ (-s) * φ x) →
    ∀ t : ℝ, 0 < t → ∫ x in {x ∈ U | Metric.infDist x Uᶜ < t}, ‖r x‖ ^ 2 ≤
      C * t ^ (1 - s / 2) * ∫ x in U, g x ^ 2 * Metric.infDist x Uᶜ ^ (-s)

/-- `b.lip.h1layer`: the integral of `g²` over the layer, for `g ∈ H¹(U)`. The user applies it to
the gradient of `h ∈ H²(U)` and to `f`. -/
def Bg.LipH1Layer.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → ∃ C : ℝ, ∀ (g : Plane → ℝ) (p : Plane → Plane),
    IsH1 U g p → ∀ t : ℝ, 0 < t → ∫ x in {x ∈ U | Metric.infDist x Uᶜ < t}, g x ^ 2 ≤
      C * t * ∫ x in U, (g x ^ 2 + ‖p x‖ ^ 2)

/-- `b.lip.weighted`, first part: for a function in `H¹₀(U)` the power of `t` is the second. -/
def Bg.LipH10Layer.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → ∃ C : ℝ, ∀ (v : Plane → ℝ) (p : Plane → Plane),
    IsH10 U v p → ∀ t : ℝ, 0 < t → ∫ x in {x ∈ U | Metric.infDist x Uᶜ < t}, v x ^ 2 ≤
      C * t ^ 2 * ∫ x in U, ‖p x‖ ^ 2

end PlanarDrift
