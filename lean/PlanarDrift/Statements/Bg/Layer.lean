module

public import PlanarDrift.Defs.Norms
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Background for Section 13: functions near the boundary of a domain, in addition to
`Statements/Bg/Lipschitz.lean`, a covering of a domain by cells, and mollification. They replace the
bound in `H^{3/4}(U)` and the density of `C_c^∞(U)` in `H^{5/4}`, §13.3. No object of the paper
occurs. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

/-- The norm of `L²(U)` with the weight `dist(x, ∂U)^{-5/4}`; the left side of
`Good.DirichletWeighted`. -/
noncomputable def layerNorm (U : Set Plane) (w : Plane → ℝ) : ℝ≥0∞ :=
  (∫⁻ x in U, ‖w x‖ₑ ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(5 / 4) : ℝ))) ^ (1 / 2 : ℝ)

/-- `Bg.LipLayer` for all exponents `0 ≤ s < 2`: the solution `w` of `-Δw = g dist^{-s}` with zero
boundary values has the energy `C t^{1-s/2} ∫ g² dist^{-s}` in the layer of width `t`.

Proof: that of `Bg.LipLayer` (`Proofs/Bg/Lipschitz/{Hardy,Layer}.lean`). The hypothesis `s < 1` is
used in `Lip.exists_hardy` only, where the sum over the layers of widths `2⁻ᵏ t` has the ratio
`2^{s-2}`. -/
def Bg.LipLayerStrong.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → ∀ s : ℝ, 0 ≤ s → s < 2 → ∃ C : ℝ,
    ∀ (g w : Plane → ℝ) (r : Plane → Plane), AEStronglyMeasurable g (volume.restrict U) →
    IntegrableOn (fun x => g x ^ 2 * Metric.infDist x Uᶜ ^ (-s)) U → IsH10 U w r →
    (∀ φ, IsTest U φ →
      ∫ x in U, ⟪r x, ∇ φ x⟫ = ∫ x in U, g x * Metric.infDist x Uᶜ ^ (-s) * φ x) →
    ∀ t : ℝ, 0 < t → ∫ x in {x ∈ U | Metric.infDist x Uᶜ < t}, ‖r x‖ ^ 2 ≤
      C * t ^ (1 - s / 2) * ∫ x in U, g x ^ 2 * Metric.infDist x Uᶜ ^ (-s)

/-- `Bg.LipH10Layer` with the energy in a layer on the right side.

Proof: that of `Bg.LipH10Layer`; the increment `v(· - h) - v` in the layer of width `t`, with `|h| =
A t`, is an integral of the gradient over segments which stay in the layer of width `(1+A) t`. First
for test functions, then by approximation. For `t` larger than a constant the layer of width `K t`
is `U`, and Poincaré's inequality is enough. -/
def Bg.LipH10LayerLocal.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → ∃ C K : ℝ, 0 < C ∧ 1 ≤ K ∧
    ∀ (v : Plane → ℝ) (p : Plane → Plane), IsH10 U v p → ∀ t : ℝ, 0 < t →
      ∫ x in {x ∈ U | Metric.infDist x Uᶜ < t}, v x ^ 2 ≤
        C * t ^ 2 * ∫ x in {x ∈ U | Metric.infDist x Uᶜ < K * t}, ‖p x‖ ^ 2

/-- A cutoff function for the layer of width `t`, with a universal constant. Proof: the convolution
of the indicator function of `{dist > t/2}` with a mollifier of radius `t/8`. -/
def Bg.LayerCutoff.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ U : Set Plane, IsOpen U → Bornology.IsBounded U → ∀ t : ℝ, 0 < t →
    ∃ χ : Plane → ℝ, IsTest U χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ U, t ≤ Metric.infDist x Uᶜ → χ x = 1) ∧
      ∀ x, ‖∇ χ x‖ ≤ C / t ∧ |Δ χ x| ≤ C / t ^ 2

/-- A function with compact support in `U` whose Laplacian, in the sense of distributions, is in
`L²`: it is approximated together with its Laplacian by test functions. Proof: mollification;
the Laplacian commutes with the convolution. -/
def Bg.MollifyLaplace.Stmt : Prop :=
  ∀ (U K : Set Plane) (v G : Plane → ℝ), IsOpen U → IsCompact K → K ⊆ U → MemLp v 2 volume →
    MemLp G 2 volume → (∀ x ∉ K, v x = 0 ∧ G x = 0) →
    (∀ φ, IsTest univ φ → ∫ x, v x * Δ φ x = ∫ x, G x * φ x) → ∀ ε : ℝ, 0 < ε →
    ∃ φ, IsTest U φ ∧ eLpNorm (fun x => φ x - v x) 2 volume ≤ ENNReal.ofReal ε ∧
      eLpNorm (fun x => Δ φ x - G x) 2 volume ≤ ENNReal.ofReal ε

/-- The averages of a function over finitely many cells, for a domain in the unit square. For every
width `t` there are a side `ℓ` and a number `M` such that for every generation `i` there are
finitely many disjoint sets `E j`, for which the distance of a function `φ` from its averages is at
most its norm in the layer of width `t`, plus `M` times a bound for its distance from the averages
over the cells of generation `i` of the squares `W` of side `ℓ` with `4W ⊆ U`.

Proof: `ℓ = 3⁻ⁿ` with `8ℓ ≤ t`; the squares `W` are those cells of generation `n` of the unit square
with `4W ⊆ U`. They cover the points of `U` outside the layer up to a null set. The `E j` are the
cells of generation `i` of these `W` (`Bg.Cells`). Then `M` is the number of the `W`. -/
def Bg.CellCover.Stmt : Prop :=
  ∀ U : Set Plane, IsOpen U → U ⊆ openSquare 0 1 → ∀ t : ℝ, 0 < t → ∃ ℓ M : ℝ, 0 < ℓ ∧ 0 ≤ M ∧
    ∀ i : ℕ, ∃ (m : ℕ) (E : Fin m → Set Plane),
      (∀ j, MeasurableSet (E j) ∧ E j ⊆ U ∧ volume (E j) ≠ 0) ∧
      Pairwise (fun j k => Disjoint (E j) (E k)) ∧
      ∀ (φ : Plane → ℝ) (A : ℝ≥0∞), MemLp φ 2 (volume.restrict U) →
        (∀ y : Plane, openSquare y (4 * ℓ) ⊆ U →
          eLpNorm (fun x => φ x - cellMean y ℓ i φ x) 2 (volume.restrict (openSquare y ℓ)) ≤ A) →
        eLpNorm (fun x => φ x - ∑ j, (E j).indicator (fun _ => ⨍ y in E j, φ y) x) 2
            (volume.restrict U) ≤
          eLpNorm φ 2 (volume.restrict {x ∈ U | Metric.infDist x Uᶜ < t}) + ENNReal.ofReal M * A

end PlanarDrift
