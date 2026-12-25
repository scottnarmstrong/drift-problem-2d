module

public import PlanarDrift.Proofs.Bg.SpacesNew.ContDiff
public import PlanarDrift.Proofs.Closing.Excess1
public import PlanarDrift.Proofs.Closing.Residual1
public import PlanarDrift.Proofs.Excess.AssemblyMean
public import PlanarDrift.Proofs.Excess.AssemblyTransfer
public import PlanarDrift.Proofs.Excess.Mean.Energy
public import PlanarDrift.Proofs.Excess.Mean.Equation
public import PlanarDrift.Proofs.Excess.Mean.Flux
public import PlanarDrift.Proofs.Excess.Mean.Integrable
public import PlanarDrift.Proofs.Excess.Mean.Local
public import PlanarDrift.Proofs.Excess.Mean.Regular
public import PlanarDrift.Proofs.Excess.Mean.Restrict
public import PlanarDrift.Proofs.Excess.Proposition.FluxSplit
public import PlanarDrift.Proofs.Excess.TilesB.FluxBound
public import PlanarDrift.Proofs.Excess.Transfer.Closed
public import PlanarDrift.Proofs.Excess.Transfer.Corrected
public import PlanarDrift.Proofs.Excess.Transfer.Defect
public import PlanarDrift.Proofs.Residual.Tests.Completion
public import PlanarDrift.Statements.Excess.Mean
public import PlanarDrift.Statements.Excess.Proposition
public import PlanarDrift.Statements.Excess.Tiles
public import PlanarDrift.Statements.Excess.Transfer

/-! The statements of `Statements/Excess`, part 2, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Excess.FluxSplit.proof : Excess.FluxSplit.Stmt :=
  Excess.FluxSplit.proof_of Excess.LocalGauge.proof

theorem Excess.LocalFluxBound.proof : Excess.LocalFluxBound.Stmt :=
  Excess.LocalFluxBound.proof_of Excess.LocalGauge.proof Residual.LocalMean.proof
    Residual.GoodMeasurable.proof

theorem Excess.Mean.proof : Excess.Mean.Stmt :=
  Excess.Mean.proof_of Bg.H1OfContDiff.proof Excess.MeanShiftRegular.proof Excess.LocalGauge.proof
    Excess.PhiEquation.proof Excess.PhiLocal.proof Excess.MeanEnergy.proof Excess.MeanFlux.proof
    Excess.FieldsIntegrable.proof Excess.Restrict.proof

theorem Excess.Transfer.proof : Excess.Transfer.Stmt :=
  Excess.Transfer.proof_of Excess.GaugeRatio.proof Excess.DefectTransfer.proof
    Excess.CorrectedTransfer.proof

end PlanarDrift
