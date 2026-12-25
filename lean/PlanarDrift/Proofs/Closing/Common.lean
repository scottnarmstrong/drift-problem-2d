module

public import PlanarDrift.Proofs.Closing.Theorems
public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Residual4
public import PlanarDrift.Proofs.Excess.Common.Main
public import PlanarDrift.Proofs.Excess.GoodAbove.Main
public import PlanarDrift.Proofs.Excess.OneScale.Main
public import PlanarDrift.Proofs.Good.DirichletLarge
public import PlanarDrift.Proofs.Model.MainTransfer

/-! **Theorem A** without hypotheses (`t.A`, §4.6): the bound at one scale
((4.10)), the random length above which all scales are good ((4.11), (4.12)), and
the Dirichlet problem in the larger squares, applied to the proofs of their hypotheses. -/

public section

namespace PlanarDrift

theorem Drift.OneScale.proof : Drift.OneScale.Stmt :=
  Drift.OneScale.proof_of Residual.NextScale.proof Excess.NextScale.proof

theorem Drift.GoodAbove.proof : Drift.GoodAbove.Stmt :=
  Drift.GoodAbove.proof_of Drift.OneScale.proof Gauge.NormsMeasurable.proof

theorem Good.DirichletLarge.proof : Good.DirichletLarge.Stmt :=
  Good.DirichletLarge.proof_of Good.OfGood.proof Good.DirichletGauged.proof

theorem Drift.Common.proof : Drift.Common.Stmt :=
  Drift.Common.proof_of Drift.Limit.proof Drift.GoodSquare.proof Good.Dirichlet.proof
    Drift.ShortLength.proof Drift.GoodAbove.proof Good.DirichletLarge.proof

theorem TheoremA.proof : TheoremA.Stmt :=
  TheoremA.proof_of Drift.Common.proof Drift.Law.proof Killed.Data.proof

end PlanarDrift
