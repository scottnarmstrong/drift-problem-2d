module

public import PlanarDrift.Proofs.Bg.YukawaSquare.Main
public import PlanarDrift.Proofs.Closing.Flow1
public import PlanarDrift.Proofs.Closing.Flow2
public import PlanarDrift.Proofs.Closing.Flow3
public import PlanarDrift.Proofs.Closing.Flow4
public import PlanarDrift.Proofs.Closing.Flow5
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Process
public import PlanarDrift.Proofs.Closing.Theorems
public import PlanarDrift.Proofs.Flow.Bonds.MeanBond
public import PlanarDrift.Proofs.Flow.Units.Anchor
public import PlanarDrift.Proofs.Flow.Variance.BondProduct
public import PlanarDrift.Proofs.Flow.Variance.CellProduct
public import PlanarDrift.Proofs.Flow.Variance.FreeProduct
public import PlanarDrift.Proofs.Flow.Variance.IsolatedProduct
public import PlanarDrift.Proofs.Flow.Variance.Leading
public import PlanarDrift.Proofs.Flow.Variance.MeanProduct
public import PlanarDrift.Proofs.Flow.Variance.ModifiedSquare
public import PlanarDrift.Proofs.Flow.Variance.SquareComparison
public import PlanarDrift.Proofs.Flow.Variance.SquareMean
public import PlanarDrift.Proofs.Flow.Variance.SquareObservables
public import PlanarDrift.Proofs.Flow.Variance.SquareOrders
public import PlanarDrift.Proofs.Flow.Variance.SquareUnfold
public import PlanarDrift.Proofs.Flow.Variance.SquareUnits
public import PlanarDrift.Proofs.Flow.Variance.Variance
public import PlanarDrift.Proofs.Flow.Variance.VarianceSplit
public import PlanarDrift.Proofs.Model.KilledData.Data
public import PlanarDrift.Proofs.Process.Variance.Displacement
public import PlanarDrift.Proofs.Process.Variance.MeanDisplacement

/-! **Proposition 7.14** without hypotheses (§§7.9–7.10), and its steps: each theorem
`X.proof_of` applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Flow.FreeProduct.proof : Flow.FreeProduct.Stmt :=
  Flow.FreeProduct.proof_of Bg.YukawaSquare.proof

theorem Flow.MeanProduct.proof : Flow.MeanProduct.Stmt :=
  Flow.MeanProduct.proof_of Flow.CellProduct.proof Flow.BondProduct.proof Flow.FreeProduct.proof
    Flow.FreeBond.proof Flow.MeanBond.proof

theorem Flow.SquareComparison.proof : Flow.SquareComparison.Stmt :=
  Flow.SquareComparison.proof_of Model.Measurable.proof Flow.Observables.proof
    Flow.Corrections.proof Flow.Modified.proof Flow.Far.proof Flow.SquareObservables.proof

theorem Flow.SquareOrders.proof : Flow.SquareOrders.Stmt :=
  Flow.SquareOrders.proof_of Flow.MeanProduct.proof Flow.IsolatedProduct.proof

theorem Flow.ModifiedSquare.proof : Flow.ModifiedSquare.Stmt :=
  Flow.ModifiedSquare.proof_of Flow.CellProduct.proof Flow.SquareUnfold.proof
    Flow.SquareMean.proof Flow.SquareOrders.proof

theorem Flow.SquareLeading.proof : Flow.SquareLeading.Stmt :=
  Flow.SquareLeading.proof_of Flow.SquareComparison.proof Flow.FreeBond.proof Flow.Coupling.proof
    Flow.Diffusivity.proof Flow.ModifiedSquare.proof Flow.SquareUnits.proof Flow.Anchor.proof
    Flow.Units.proof Flow.Running.proof

theorem Flow.Variance.proof : Flow.Variance.Stmt :=
  Flow.Variance.proof_of Flow.SquareLeading.proof Flow.VarianceSplit.proof Flow.Running.proof
    Flow.Limit.proof

theorem MeanDisplacement.proof : MeanDisplacement.Stmt :=
  MeanDisplacement.proof_of Flow.Variance.proof Process.Displacement.proof Drift.Limit.proof
    Drift.TheoremB.proof Drift.Law.proof Killed.Data.proof Process.ParticleKernel.proof
    Process.Running.proof

end PlanarDrift
