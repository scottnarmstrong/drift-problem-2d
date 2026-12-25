module

public import PlanarDrift.Defs.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Background, node `b.whitney`: Whitney squares of a bounded open set (§8.2). -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- `b.whitney`. A bounded open set is, up to a null set, the union of countably many disjoint open
squares, listed by centre and side. With universal constants: the square of four times the side is
still in `U`; in the doubled square the distance to the complement of `U` is comparable to the side;
the doubled squares overlap at most `N` times. The last two clauses are the sums over the squares,
stated because every user needs them.

`U` is bounded, so that its complement is not empty and `infDist` is the distance. For `U = ∅` the
family is empty.

Port: `WhitneyCover`, `exists_whitneyCover` of EllipticRegularityLean
(`PDEFoundation/Analysis/Gehring/Whitney.lean`) with the parameter `σ = 2`: then the distance in the
doubled square lies between `l` and `5.5 √2 l`. New are the overlap and the sums. -/
def Bg.Whitney.Stmt : Prop :=
  ∃ N : ℕ, ∀ U : Set Plane, IsOpen U → Bornology.IsBounded U → ∃ S : Set (Plane × ℝ), S.Countable ∧
    (∀ q ∈ S, 0 < q.2 ∧ openSquare q.1 (4 * q.2) ⊆ U ∧ ∀ x ∈ openSquare q.1 (2 * q.2),
      q.2 ≤ Metric.infDist x Uᶜ ∧ Metric.infDist x Uᶜ ≤ 8 * q.2) ∧
    S.PairwiseDisjoint (fun q => openSquare q.1 q.2) ∧
    volume (U \ ⋃ q ∈ S, openSquare q.1 q.2) = 0 ∧
    (∀ x, {q ∈ S | x ∈ openSquare q.1 (2 * q.2)}.encard ≤ N) ∧
    ∀ f : Plane → ℝ≥0∞, AEMeasurable f (volume.restrict U) →
      ∑' q : S, ∫⁻ x in openSquare q.1.1 q.1.2, f x = ∫⁻ x in U, f x ∧
      ∑' q : S, ∫⁻ x in openSquare q.1.1 (2 * q.1.2), f x ≤ N * ∫⁻ x in U, f x

end PlanarDrift
