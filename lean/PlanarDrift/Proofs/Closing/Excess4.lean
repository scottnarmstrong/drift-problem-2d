module

public import PlanarDrift.Proofs.Bg.Triadic.Cells
public import PlanarDrift.Proofs.Closing.Density4
public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Excess1
public import PlanarDrift.Proofs.Closing.Excess2
public import PlanarDrift.Proofs.Closing.Excess3
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Residual1
public import PlanarDrift.Proofs.Closing.Residual4
public import PlanarDrift.Proofs.Excess.AssemblyFluxes
public import PlanarDrift.Proofs.Excess.AssemblyGoal
public import PlanarDrift.Proofs.Excess.AssemblyInduction
public import PlanarDrift.Proofs.Excess.AssemblyTiles
public import PlanarDrift.Proofs.Excess.Theorems.GoodSquare
public import PlanarDrift.Proofs.Excess.TilesA.Crude
public import PlanarDrift.Proofs.Excess.TilesA.Few
public import PlanarDrift.Proofs.Excess.TilesA.Residual
public import PlanarDrift.Proofs.Excess.TilesB.FluxMean
public import PlanarDrift.Proofs.Residual.Tests.Completion
public import PlanarDrift.Statements.Excess.Main
public import PlanarDrift.Statements.Excess.Proposition
public import PlanarDrift.Statements.Excess.Theorems
public import PlanarDrift.Statements.Excess.Tiles

/-! The statements of `Statements/Excess`, part 4, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Excess.LocalFluxMean.proof : Excess.LocalFluxMean.Stmt :=
  Excess.LocalFluxMean.proof_of Excess.TileFlow.proof Excess.Mean.proof Residual.GoodProb.proof
    Density.Moments.proof Excess.LocalGauge.proof Residual.LocalMean.proof
    Residual.GoodMeasurable.proof Gauge.NormsMeasurable.proof Model.Continuous.proof

theorem Excess.Fluxes.proof : Excess.Fluxes.Stmt :=
  Excess.Fluxes.proof_of Excess.TileFlow.proof Excess.Preliminary.proof Excess.FluxSplit.proof
    Excess.FluxDefectPair.proof Excess.LocalGauge.proof Excess.LocalFluxBound.proof
    Excess.LocalFluxMean.proof Excess.Concentration.proof

theorem Excess.FewTiles.proof : Excess.FewTiles.Stmt :=
  Excess.FewTiles.proof_of Excess.TileFlow.proof Residual.GoodCount.proof

theorem Excess.TileCrudeProb.proof : Excess.TileCrudeProb.Stmt :=
  Excess.TileCrudeProb.proof_of Density.Squares.proof

theorem Excess.TileResidualProb.proof : Excess.TileResidualProb.Stmt :=
  Excess.TileResidualProb.proof_of Residual.NextScale.proof Residual.Increments.proof

theorem Excess.Tiles.proof : Excess.Tiles.Stmt :=
  Excess.Tiles.proof_of Excess.TileFlow.proof Excess.TileCrudeProb.proof
    Excess.TileResidualProb.proof Excess.FewTiles.proof Excess.TileCompletion.proof
    Excess.SmallTile.proof Residual.CompletionExists.proof Residual.CompletionAverage.proof
    Residual.GoodMeasurable.proof Gauge.NormsMeasurable.proof Model.Continuous.proof

theorem Excess.Goal.proof : Excess.Goal.Stmt :=
  Excess.Goal.proof_of Bg.Cells.proof Excess.LocalGauge.proof Excess.TileFlow.proof
    Excess.Tiles.proof Excess.Preliminary.proof Excess.Fluxes.proof Excess.Contraction.proof

theorem Excess.NextScale.proof : Excess.NextScale.Stmt :=
  Excess.NextScale.proof_of Excess.Goal.proof Residual.NextScale.proof

theorem Drift.GoodSquare.proof : Drift.GoodSquare.Stmt :=
  Drift.GoodSquare.proof_of Residual.NextScale.proof Excess.NextScale.proof

theorem InductionTheorem.proof : InductionTheorem.Stmt :=
  InductionTheorem.proof_of BC.Small.proof Residual.NextScale.proof Excess.NextScale.proof
    Density.Moments.proof Gauge.NormsMeasurable.proof

end PlanarDrift
