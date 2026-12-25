module

public import PlanarDrift.Proofs.Closing.Flow4
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Model2
public import PlanarDrift.Proofs.Closing.Residual1
public import PlanarDrift.Proofs.Closing.Residual2
public import PlanarDrift.Proofs.Residual.CovTail.Main
public import PlanarDrift.Proofs.Residual.Large.Large
public import PlanarDrift.Proofs.Residual.Params.DBound
public import PlanarDrift.Proofs.Residual.Params.Params
public import PlanarDrift.Proofs.Residual.Params.Smallest
public import PlanarDrift.Proofs.Residual.Params.Subdivide
public import PlanarDrift.Proofs.Residual.SumCov.Main
public import PlanarDrift.Proofs.Residual.Tests.Completion
public import PlanarDrift.Proofs.Residual.Tests.TestsDensity
public import PlanarDrift.Statements.Residual.AllScales
public import PlanarDrift.Statements.Residual.Leading
public import PlanarDrift.Statements.Residual.Params

/-! The statements of `Statements/Residual`, part 3, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Residual.Params.proof : Residual.Params.Stmt :=
  Residual.Params.proof_of Flow.Running.proof

theorem Residual.CovTail.proof : Residual.CovTail.Stmt :=
  Residual.CovTail.proof_of Residual.Params.proof Flow.Displacement.proof

theorem Residual.DBound.proof : Residual.DBound.Stmt :=
  Residual.DBound.proof_of Flow.Running.proof Residual.TestsDensity.proof
    Residual.ComparisonSize.proof

theorem Residual.Large.proof : Residual.Large.Stmt :=
  Residual.Large.proof_of Flow.Running.proof Model.Continuous.proof Residual.DBound.proof
    Residual.ComparisonField.proof Residual.LocalField.proof Residual.GoodMeasurable.proof
    Residual.CompletionAverage.proof

theorem Residual.Smallest.proof : Residual.Smallest.Stmt :=
  Residual.Smallest.proof_of Flow.Running.proof

theorem Residual.Subdivide.proof : Residual.Subdivide.Stmt :=
  Residual.Subdivide.proof_of Flow.Running.proof Residual.TestsDensity.proof
    Residual.ComparisonSize.proof Model.Continuous.proof

theorem Residual.SumCov.proof : Residual.SumCov.Stmt :=
  Residual.SumCov.proof_of Model.Continuous.proof Covariance.proof Covariance.Pointwise.proof
    Flow.Running.proof Residual.Params.proof

end PlanarDrift
