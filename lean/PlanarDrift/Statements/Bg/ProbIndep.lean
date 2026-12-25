module

public import PlanarDrift.Defs.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Sets.Opens

/-! Background, node `b.finite.independence`: from (P2), which concerns two sets (§1.1), to any
family of sets with mutual distances at least one. Used at §5.1, §9.2, §9.3,
§10.2, §10.3, §11.2, §11.4 and §12.6; the paper does it without a word. -/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace

namespace PlanarDrift

/-- `b.finite.independence`. Let `F U` be the σ-algebra of the information in the open set `U`; it
is any monotone family with (P2). If the sets `V i` have mutual distances at least one, then the
σ-algebras `F (V i)` are independent, and so are variables `Y i` which are determined by the
information in `V i`. The index set may be infinite. The family `F` is `fieldSigma b` of
`Defs/Drift.lean`, or the corresponding one on the space of drifts. Proof: induction, with the
union of the sets which come before. Port of drift-lean, `Foundations/ProbIndep/Generic.lean`,
`iIndep_of_pairwise_sep` and `iIndepFun_of_pairwise_sep`. -/
def Bg.SeparatedIndep.Stmt : Prop :=
  ∀ (Ω ι : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Opens Plane → MeasurableSpace Ω), (∀ U V, U ≤ V → F U ≤ F V) →
    (∀ U V : Opens Plane, (∀ x ∈ U, ∀ y ∈ V, 1 ≤ dist x y) → Indep (F U) (F V) P) →
    ∀ V : ι → Opens Plane, (∀ i j, i ≠ j → ∀ x ∈ V i, ∀ y ∈ V j, 1 ≤ dist x y) →
      iIndep (fun i => F (V i)) P ∧
      ∀ (β : ι → Type) [∀ i, MeasurableSpace (β i)] (Y : ∀ i, Ω → β i),
        (∀ i, Measurable[F (V i)] (Y i)) → iIndepFun Y P

end PlanarDrift
