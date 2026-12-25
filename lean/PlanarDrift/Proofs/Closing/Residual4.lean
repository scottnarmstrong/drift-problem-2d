module

public import PlanarDrift.Proofs.Bg.Elementary.LatticePartition
public import PlanarDrift.Proofs.Closing.Density4
public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Flow4
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Residual1
public import PlanarDrift.Proofs.Closing.Residual2
public import PlanarDrift.Proofs.Closing.Residual3
public import PlanarDrift.Proofs.Residual.Assembly
public import PlanarDrift.Proofs.Residual.AssemblyScales
public import PlanarDrift.Proofs.Residual.AssemblyVariance
public import PlanarDrift.Proofs.Residual.LeadingA.Local
public import PlanarDrift.Proofs.Residual.LeadingA.VarLocal
public import PlanarDrift.Proofs.Residual.LeadingB.BernsteinMain
public import PlanarDrift.Proofs.Residual.LeadingB.GaussMain
public import PlanarDrift.Proofs.Residual.LeadingB.MeanMain
public import PlanarDrift.Proofs.Residual.Params.Crude
public import PlanarDrift.Proofs.Residual.Params.FewBad
public import PlanarDrift.Proofs.Residual.Params.SmallPower
public import PlanarDrift.Proofs.Residual.Tests.Completion
public import PlanarDrift.Proofs.Residual.Tests.GoodCount
public import PlanarDrift.Proofs.Residual.Tests.GoodProb
public import PlanarDrift.Proofs.Residual.Tests.TestsField
public import PlanarDrift.Statements.Residual.AllScales
public import PlanarDrift.Statements.Residual.Leading
public import PlanarDrift.Statements.Residual.LocallyGood
public import PlanarDrift.Statements.Residual.Main

/-! The statements of `Statements/Residual`, part 4, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Residual.Crude.proof : Residual.Crude.Stmt :=
  Residual.Crude.proof_of Flow.Running.proof Density.Moments.proof Residual.Flux.proof
    Model.Continuous.proof

theorem Residual.GoodProb.proof : Residual.GoodProb.Stmt :=
  Residual.GoodProb.proof_of Gauge.NormsMeasurable.proof Model.Continuous.proof
    Density.Moments.proof

theorem Residual.GoodCount.proof : Residual.GoodCount.Stmt :=
  Residual.GoodCount.proof_of Residual.GoodProb.proof Residual.GoodMeasurable.proof

theorem Residual.FewBad.proof : Residual.FewBad.Stmt :=
  Residual.FewBad.proof_of Flow.Running.proof Residual.GoodCount.proof
    Residual.CompletionExists.proof

theorem Residual.Local.proof : Residual.Local.Stmt :=
  Residual.Local.proof_of Model.Continuous.proof Residual.GoodMeasurable.proof
    Residual.LocalMean.proof Residual.CompletionExists.proof Residual.CompletionAverage.proof
    Residual.Unique.proof Residual.Params.proof Residual.GoodProb.proof Density.Moments.proof

theorem Residual.Mean.proof : Residual.Mean.Stmt :=
  Residual.Mean.proof_of Residual.SmallPower.proof Residual.Params.proof Residual.LocalField.proof
    Residual.Local.proof Model.Continuous.proof

theorem Residual.VarLocal.proof : Residual.VarLocal.Stmt :=
  Residual.VarLocal.proof_of Residual.LocalField.proof Residual.LocalShift.proof
    Residual.Local.proof Residual.Params.proof Residual.SmallPower.proof

theorem Residual.Variance.proof : Residual.Variance.Stmt :=
  Residual.Variance.proof_of Residual.VarLocal.proof Residual.SumCov.proof Residual.CovTail.proof

theorem Residual.Bernstein.proof : Residual.Bernstein.Stmt :=
  Residual.Bernstein.proof_of Residual.SmallPower.proof Residual.Params.proof
    Residual.LocalField.proof Residual.Mean.proof Residual.Variance.proof

theorem Residual.Gauss.proof : Residual.Gauss.Stmt :=
  Residual.Gauss.proof_of Residual.SmallPower.proof Residual.Params.proof
    Residual.LocalField.proof Residual.Bernstein.proof

theorem Residual.AllScales.proof : Residual.AllScales.Stmt :=
  Residual.AllScales.proof_of Residual.SmallPower.proof Residual.Params.proof Residual.Gauss.proof
    Residual.Crude.proof Residual.FewBad.proof Residual.Subdivide.proof Residual.Smallest.proof
    Residual.Large.proof

theorem Residual.Increments.proof : Residual.Increments.Stmt :=
  Residual.Increments.proof_of Bg.LatticePartition.proof Gauge.Affine.proof Residual.Params.proof
    Residual.TestsField.proof Residual.AllScales.proof

theorem Residual.NextScale.proof : Residual.NextScale.Stmt :=
  Residual.NextScale.proof_of Bg.LatticePartition.proof Gauge.Affine.proof
    Residual.SmallPower.proof Residual.Params.proof Residual.TestsField.proof Residual.Gauss.proof
    Residual.AllScales.proof

end PlanarDrift
