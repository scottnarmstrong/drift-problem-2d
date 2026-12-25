module

public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Excess1
public import PlanarDrift.Proofs.Closing.Flow1
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Model2
public import PlanarDrift.Proofs.Flow.BlocksMixed.Main
public import PlanarDrift.Proofs.Flow.BlocksShort.Main
public import PlanarDrift.Proofs.Flow.Bonds.MeanBond
public import PlanarDrift.Proofs.Flow.Comparison.RegularSum
public import PlanarDrift.Proofs.Flow.HighOrders.DiffusivitySharp
public import PlanarDrift.Proofs.Flow.HighOrders.HighOrders
public import PlanarDrift.Proofs.Flow.SixBlocks.Main
public import PlanarDrift.Proofs.Flow.Square.CellSquare
public import PlanarDrift.Proofs.Flow.Square.Exit
public import PlanarDrift.Proofs.Flow.Square.Patch
public import PlanarDrift.Proofs.Flow.Unfold.Coupling
public import PlanarDrift.Proofs.Flow.Unfold.Unfold
public import PlanarDrift.Proofs.Model.KilledA.Solves
public import PlanarDrift.Statements.Flow.Comparison
public import PlanarDrift.Statements.Flow.Coupling
public import PlanarDrift.Statements.Flow.FourStep
public import PlanarDrift.Statements.Flow.Six
public import PlanarDrift.Statements.Flow.Square

/-! The statements of `Statements/Flow`, part 2, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Flow.Unfold.proof : Flow.Unfold.Stmt :=
  Flow.Unfold.proof_of Flow.MeanBond.proof

theorem Flow.Coupling.proof : Flow.Coupling.Stmt :=
  Flow.Coupling.proof_of Flow.Unfold.proof Flow.Orders.proof Flow.FourDifference.proof
    Flow.FourShort.proof Flow.FourLong.proof

theorem Flow.HighOrders.proof : Flow.HighOrders.Stmt :=
  Flow.HighOrders.proof_of Flow.FiveBlocks.proof Flow.SixBlocks.proof Flow.BlocksMixed.proof
    Flow.BlocksShort.proof

theorem Flow.DiffusivitySharp.proof : Flow.DiffusivitySharp.Stmt :=
  Flow.DiffusivitySharp.proof_of Flow.HighOrders.proof

theorem Flow.Exit.proof : Flow.Exit.Stmt :=
  Flow.Exit.proof_of Killed.Solves.proof Killed.Order.proof

theorem Flow.Patch.proof : Flow.Patch.Stmt :=
  Flow.Patch.proof_of Killed.Solves.proof

theorem Flow.Regular.proof : Flow.Regular.Stmt :=
  Flow.Regular.proof_of TK.Primal.proof Excess.LocalGauge.proof Gauge.Density.proof
    Gauge.Residual.proof Flow.CellSquare.proof

end PlanarDrift
