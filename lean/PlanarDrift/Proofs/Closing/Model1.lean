module

public import PlanarDrift.Proofs.Bg.Prob.SeparatedIndep
public import PlanarDrift.Proofs.Model.Continuity.Fields
public import PlanarDrift.Proofs.Model.Continuity.Measurable
public import PlanarDrift.Proofs.Model.Covariance.Marginals
public import PlanarDrift.Proofs.Model.Drift.Sigma
public import PlanarDrift.Proofs.Model.Gauge.Affine
public import PlanarDrift.Proofs.Model.Gauge.Density
public import PlanarDrift.Proofs.Model.Gauge.Duality
public import PlanarDrift.Proofs.Model.Gauge.Local
public import PlanarDrift.Proofs.Model.Gauge.Residual
public import PlanarDrift.Proofs.Model.Resolvent.Affine
public import PlanarDrift.Proofs.Model.Resolvent.Born
public import PlanarDrift.Proofs.Model.Resolvent.Kernel
public import PlanarDrift.Proofs.Model.Resolvent.Solves
public import PlanarDrift.Proofs.Model.Resolvent.Unique
public import PlanarDrift.Proofs.Model.SetupIndep
public import PlanarDrift.Proofs.Model.SetupLaw
public import PlanarDrift.Statements.Model.Continuity
public import PlanarDrift.Statements.Model.Covariance
public import PlanarDrift.Statements.Model.Drift
public import PlanarDrift.Statements.Model.Gauge
public import PlanarDrift.Statements.Model.Transfer

/-! The statements of `Statements/Model`, part 1, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Gauge.Density.proof : Gauge.Density.Stmt :=
  Gauge.Density.proof_of Resolvent.Born.proof Resolvent.Kernel.proof

theorem Gauge.Duality.proof : Gauge.Duality.Stmt :=
  Gauge.Duality.proof_of Resolvent.Kernel.proof

theorem Model.Measurable.proof : Model.Measurable.Stmt :=
  Model.Measurable.proof_of Resolvent.Born.proof

theorem Covariance.Marginals.proof : Covariance.Marginals.Stmt :=
  Covariance.Marginals.proof_of Model.Measurable.proof Resolvent.Law.proof Resolvent.Affine.proof
    Gauge.Duality.proof Gauge.Density.proof

theorem Drift.Independent.proof : Drift.Independent.Stmt :=
  Drift.Independent.proof_of Bg.SeparatedIndep.proof

theorem Drift.Law.proof : Drift.Law.Stmt :=
  Drift.Law.proof_of Drift.Sigma.proof

theorem Gauge.Affine.proof : Gauge.Affine.Stmt :=
  Gauge.Affine.proof_of Resolvent.Affine.proof

theorem Gauge.Local.proof : Gauge.Local.Stmt :=
  Gauge.Local.proof_of Resolvent.Unique.proof

theorem Gauge.Residual.proof : Gauge.Residual.Stmt :=
  Gauge.Residual.proof_of Resolvent.Kernel.proof

theorem Model.Continuous.proof : Model.Continuous.Stmt :=
  Model.Continuous.proof_of Resolvent.Kernel.proof Resolvent.Law.proof Resolvent.Solves.proof
    Resolvent.Unique.proof Gauge.Duality.proof Gauge.Density.proof Gauge.Residual.proof

end PlanarDrift
