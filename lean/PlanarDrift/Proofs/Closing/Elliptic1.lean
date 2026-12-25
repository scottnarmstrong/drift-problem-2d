module

public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Elliptic.AssemblyDual
public import PlanarDrift.Proofs.Elliptic.AssemblyInterior
public import PlanarDrift.Proofs.Elliptic.AssemblySmall
public import PlanarDrift.Proofs.Elliptic.Coarse.Cover
public import PlanarDrift.Proofs.Elliptic.Coarse.Energy
public import PlanarDrift.Proofs.Elliptic.Coarse.Pairs
public import PlanarDrift.Proofs.Elliptic.Coarse.Weak
public import PlanarDrift.Proofs.Elliptic.Dipole.SmallLengths
public import PlanarDrift.Proofs.Elliptic.Dual.DualField
public import PlanarDrift.Proofs.Elliptic.Dual.OneScale
public import PlanarDrift.Proofs.Elliptic.GaugeNorms.Averages
public import PlanarDrift.Proofs.Elliptic.GaugeNorms.Current
public import PlanarDrift.Proofs.Elliptic.GaugeNorms.DensityMean
public import PlanarDrift.Proofs.Elliptic.GaugeNorms.Divergence
public import PlanarDrift.Proofs.Elliptic.GaugeNorms.Measurable
public import PlanarDrift.Proofs.Elliptic.Interior.Absorbed
public import PlanarDrift.Proofs.Elliptic.Interior.Caccioppoli
public import PlanarDrift.Proofs.Elliptic.Interior.ContinuousVersion
public import PlanarDrift.Proofs.Elliptic.Interior.SupBound
public import PlanarDrift.Proofs.Elliptic.Interior.Telescope
public import PlanarDrift.Proofs.Elliptic.Lines.Drift
public import PlanarDrift.Proofs.Elliptic.Lines.Equations
public import PlanarDrift.Proofs.Elliptic.Lines.Restriction
public import PlanarDrift.Proofs.Elliptic.Norms.Gradient
public import PlanarDrift.Proofs.Elliptic.Norms.Source
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Changes
public import PlanarDrift.Proofs.Elliptic.SecondOrder.SecondOrder
public import PlanarDrift.Proofs.Elliptic.SmallA.Diffusivity
public import PlanarDrift.Proofs.Elliptic.SmallA.ExcessBound
public import PlanarDrift.Proofs.Elliptic.SmallA.LinearResidual
public import PlanarDrift.Proofs.Elliptic.SmallA.LinearSup
public import PlanarDrift.Proofs.Elliptic.SmallA.Series
public import PlanarDrift.Proofs.Elliptic.SmallB.ExcessTail
public import PlanarDrift.Proofs.Elliptic.SmallB.Remainder
public import PlanarDrift.Proofs.Elliptic.SmallB.ResidualTail
public import PlanarDrift.Proofs.Good.Exit.GaugeEquations
public import PlanarDrift.Proofs.Model.Resolvent.Affine
public import PlanarDrift.Proofs.Model.Resolvent.Kernel
public import PlanarDrift.Statements.Elliptic.Dual
public import PlanarDrift.Statements.Elliptic.Equations
public import PlanarDrift.Statements.Elliptic.Gauge
public import PlanarDrift.Statements.Elliptic.Interior
public import PlanarDrift.Statements.Elliptic.Lines
public import PlanarDrift.Statements.Elliptic.SecondOrder
public import PlanarDrift.Statements.Elliptic.Small

/-! The statements of `Statements/Elliptic`, part 1, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Gauge.Divergence.proof : Gauge.Divergence.Stmt :=
  Gauge.Divergence.proof_of Gauge.Density.proof

theorem BC.Remainder.proof : BC.Remainder.Stmt :=
  BC.Remainder.proof_of BC.Series.proof Gauge.Divergence.proof

theorem BC.ExcessTail.proof : BC.ExcessTail.Stmt :=
  BC.ExcessTail.proof_of BC.Series.proof BC.Diffusivity.proof BC.ExcessBound.proof
    BC.Remainder.proof BC.LinearSup.proof Gauge.Divergence.proof

theorem BC.ResidualTail.proof : BC.ResidualTail.Stmt :=
  BC.ResidualTail.proof_of BC.LinearResidual.proof BC.Remainder.proof Gauge.Divergence.proof

theorem BC.Small.proof : BC.Small.Stmt :=
  BC.Small.proof_of BC.ResidualTail.proof BC.ExcessTail.proof

theorem BC.SmallLengths.proof : BC.SmallLengths.Stmt :=
  BC.SmallLengths.proof_of BC.SecondOrder.proof

theorem Gauge.Averages.proof : Gauge.Averages.Stmt :=
  Gauge.Averages.proof_of Gauge.Divergence.proof

theorem Gauge.Current.proof : Gauge.Current.Stmt :=
  Gauge.Current.proof_of Gauge.Density.proof Gauge.Residual.proof

theorem Gauge.DensityMean.proof : Gauge.DensityMean.Stmt :=
  Gauge.DensityMean.proof_of Gauge.Duality.proof Resolvent.Affine.proof Resolvent.Law.proof
    Model.Measurable.proof

theorem Gauge.NormsMeasurable.proof : Gauge.NormsMeasurable.Stmt :=
  Gauge.NormsMeasurable.proof_of Model.Continuous.proof Gauge.Density.proof Gauge.Residual.proof

theorem TK.OneScale.proof : TK.OneScale.Stmt :=
  TK.OneScale.proof_of TK.PairExists.proof TK.PairIdentities.proof TK.WeakNorm.proof

theorem TK.DualField.proof : TK.DualField.Stmt :=
  TK.DualField.proof_of TK.OneScale.proof

theorem TK.Dual.proof : TK.Dual.Stmt :=
  TK.Dual.proof_of TK.NormsSource.proof TK.DualField.proof TK.NormsGradient.proof

theorem TK.Absorbed.proof : TK.Absorbed.Stmt :=
  TK.Absorbed.proof_of TK.Dual.proof

theorem TK.CaccioppoliStep.proof : TK.CaccioppoliStep.Stmt :=
  TK.CaccioppoliStep.proof_of TK.SquaresCover.proof TK.Absorbed.proof

theorem TK.DualZero.proof : TK.DualZero.Stmt :=
  TK.DualZero.proof_of TK.Dual.proof TK.NormsGradient.proof

theorem TK.InteriorEnergy.proof : TK.InteriorEnergy.Stmt :=
  TK.InteriorEnergy.proof_of TK.GridChange.proof TK.SquaresCover.proof TK.Absorbed.proof
    TK.CaccioppoliStep.proof TK.Dual.proof

theorem TK.LineSquare.proof : TK.LineSquare.Stmt :=
  TK.LineSquare.proof_of TK.NormsGradient.proof

theorem TK.Telescope.proof : TK.Telescope.Stmt :=
  TK.Telescope.proof_of TK.LineSquare.proof

theorem TK.SupBound.proof : TK.SupBound.Stmt :=
  TK.SupBound.proof_of TK.Telescope.proof TK.SquaresCover.proof TK.DualZero.proof

theorem TK.Interior.proof : TK.Interior.Stmt :=
  TK.Interior.proof_of TK.GridChange.proof TK.SquaresCover.proof TK.InteriorEnergy.proof
    TK.SupBound.proof TK.ContinuousVersion.proof

theorem TK.Lines.proof : TK.Lines.Stmt :=
  TK.Lines.proof_of TK.NormsGradient.proof

theorem TK.Primal.proof : TK.Primal.Stmt :=
  TK.Primal.proof_of Good.GaugePrimal.proof

theorem TK.Ratio.proof : TK.Ratio.Stmt :=
  TK.Ratio.proof_of Good.GaugeAdjoint.proof

theorem TK.SourceField.proof : TK.SourceField.Stmt :=
  TK.SourceField.proof_of TK.NormsSource.proof

theorem TK.WeightedDrift.proof : TK.WeightedDrift.Stmt :=
  TK.WeightedDrift.proof_of Good.GaugeAdjoint.proof TK.Interior.proof

end PlanarDrift
