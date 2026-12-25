module

public import PlanarDrift.Proofs.Bg.Mean.Exchange
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Model.Continuity.Killed
public import PlanarDrift.Proofs.Model.Covariance.Decay
public import PlanarDrift.Proofs.Model.Covariance.Pointwise
public import PlanarDrift.Proofs.Model.Covariance.Running
public import PlanarDrift.Proofs.Model.KilledA.Kernel
public import PlanarDrift.Proofs.Model.KilledA.Solves
public import PlanarDrift.Proofs.Model.KilledB.Affine
public import PlanarDrift.Proofs.Model.KilledB.Decay
public import PlanarDrift.Proofs.Model.KilledB.Difference
public import PlanarDrift.Proofs.Model.KilledB.Local
public import PlanarDrift.Proofs.Model.KilledB.Order
public import PlanarDrift.Proofs.Model.KilledData.Data
public import PlanarDrift.Proofs.Model.Resolvent.Affine
public import PlanarDrift.Proofs.Model.Resolvent.Kernel
public import PlanarDrift.Proofs.Model.Resolvent.Solves
public import PlanarDrift.Proofs.Model.Resolvent.Unique
public import PlanarDrift.Proofs.Model.SetupCovariance
public import PlanarDrift.Statements.Model.Continuity
public import PlanarDrift.Statements.Model.Covariance
public import PlanarDrift.Statements.Model.Killed

/-! The statements of `Statements/Model`, part 2, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Covariance.Decay.proof : Covariance.Decay.Stmt :=
  Covariance.Decay.proof_of Model.Measurable.proof Resolvent.Law.proof Gauge.Local.proof

theorem Covariance.Pointwise.proof : Covariance.Pointwise.Stmt :=
  Covariance.Pointwise.proof_of Covariance.Marginals.proof Gauge.Residual.proof Gauge.Local.proof

theorem Running.proof : Running.Stmt :=
  Running.proof_of Model.Measurable.proof Resolvent.Law.proof Resolvent.Affine.proof
    Covariance.Marginals.proof Covariance.Pointwise.proof

theorem Covariance.proof : Covariance.Stmt :=
  Covariance.proof_of Bg.MeanExchange.proof Covariance.Marginals.proof Covariance.Decay.proof
    Running.proof

theorem Killed.Affine.proof : Killed.Affine.Stmt :=
  Killed.Affine.proof_of Killed.Solves.proof Killed.Adjoint.proof

theorem Killed.Continuous.proof : Killed.Continuous.Stmt :=
  Killed.Continuous.proof_of Killed.Solves.proof Killed.Adjoint.proof Killed.Kernel.proof
    Resolvent.Kernel.proof

theorem Killed.Decay.proof : Killed.Decay.Stmt :=
  Killed.Decay.proof_of Killed.Solves.proof Resolvent.Law.proof

theorem Killed.Difference.proof : Killed.Difference.Stmt :=
  Killed.Difference.proof_of Killed.Solves.proof Killed.Data.proof Resolvent.Law.proof

theorem Killed.Local.proof : Killed.Local.Stmt :=
  Killed.Local.proof_of Killed.Solves.proof Killed.Adjoint.proof

theorem Killed.Order.proof : Killed.Order.Stmt :=
  Killed.Order.proof_of Killed.Solves.proof Resolvent.Law.proof Resolvent.Solves.proof
    Resolvent.Unique.proof

end PlanarDrift
