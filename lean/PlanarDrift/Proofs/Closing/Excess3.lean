module

public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Excess1
public import PlanarDrift.Proofs.Closing.Excess2
public import PlanarDrift.Proofs.Closing.Flow4
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Residual1
public import PlanarDrift.Proofs.Elliptic.SmallA.ExcessBound
public import PlanarDrift.Proofs.Elliptic.SmallA.Series
public import PlanarDrift.Proofs.Excess.TilesA.Completion
public import PlanarDrift.Proofs.Excess.TilesA.Flow
public import PlanarDrift.Proofs.Excess.TilesB.Concentration
public import PlanarDrift.Proofs.Excess.TilesB.SmallTile
public import PlanarDrift.Proofs.Residual.Tests.Completion
public import PlanarDrift.Statements.Excess.Tiles

/-! The statements of `Statements/Excess`, part 3, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Excess.TileFlow.proof : Excess.TileFlow.Stmt :=
  Excess.TileFlow.proof_of Flow.Running.proof

theorem Excess.Concentration.proof : Excess.Concentration.Stmt :=
  Excess.Concentration.proof_of Excess.TileFlow.proof Excess.LocalFluxBound.proof
    Residual.LocalMean.proof Residual.GoodMeasurable.proof Gauge.NormsMeasurable.proof
    Model.Continuous.proof

theorem Excess.SmallTile.proof : Excess.SmallTile.Stmt :=
  Excess.SmallTile.proof_of Excess.TileFlow.proof Excess.Transfer.proof BC.Series.proof
    BC.ExcessBound.proof Excess.LocalGauge.proof

theorem Excess.TileCompletion.proof : Excess.TileCompletion.Stmt :=
  Excess.TileCompletion.proof_of Excess.TileFlow.proof Excess.Transfer.proof

end PlanarDrift
