module

public import PlanarDrift.Proofs.Closing.Density1
public import PlanarDrift.Proofs.Closing.Dirichlet2
public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Flow4
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Model2
public import PlanarDrift.Proofs.Density.Disk.MassBall
public import PlanarDrift.Proofs.Density.Octave.Kill
public import PlanarDrift.Proofs.Density.Octave.Local
public import PlanarDrift.Proofs.Density.Octave.Spectrum
public import PlanarDrift.Proofs.Density.Octave.Variance
public import PlanarDrift.Proofs.Density.ShellB.Second
public import PlanarDrift.Proofs.Density.TileSums.Bound
public import PlanarDrift.Proofs.Model.KilledA.Solves
public import PlanarDrift.Proofs.Model.Resolvent.Kernel
public import PlanarDrift.Statements.Density.Disk
public import PlanarDrift.Statements.Density.Neighbors
public import PlanarDrift.Statements.Density.Octave
public import PlanarDrift.Statements.Density.Shell

/-! The statements of `Statements/Density`, part 3, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Density.Kill.proof : Density.Kill.Stmt :=
  Density.Kill.proof_of Killed.Solves.proof Killed.Order.proof Model.Measurable.proof
    Killed.Local.proof Gauge.Duality.proof Gauge.Divergence.proof Resolvent.Law.proof
    Model.Continuous.proof Flow.Displacement.proof

theorem Density.MassBall.proof : Density.MassBall.Stmt :=
  Density.MassBall.proof_of Killed.Solves.proof Flow.Displacement.proof

theorem Density.OctaveLocal.proof : Density.OctaveLocal.Stmt :=
  Density.OctaveLocal.proof_of Density.Kill.proof Density.Ring.proof Flow.Running.proof
    Model.Continuous.proof

theorem Density.OctaveVariance.proof : Density.OctaveVariance.Stmt :=
  Density.OctaveVariance.proof_of Density.Kill.proof Density.Ring.proof Model.Continuous.proof
    Gauge.Residual.proof Covariance.Pointwise.proof Covariance.proof Flow.Running.proof

theorem Density.ShellSecond.proof : Density.ShellSecond.Stmt :=
  Density.ShellSecond.proof_of Density.ShellLengths.proof Density.ShellWeight.proof
    Density.OctaveVariance.proof Density.OctaveLocal.proof Model.Continuous.proof

theorem Density.Spectrum.proof : Density.Spectrum.Stmt :=
  Density.Spectrum.proof_of Density.Kill.proof Density.Ring.proof Model.Continuous.proof
    Gauge.Residual.proof Covariance.Pointwise.proof Covariance.proof

theorem Density.TypicalBound.proof : Density.TypicalBound.Stmt :=
  Density.TypicalBound.proof_of Good.Harnack.proof Good.Averages.proof Density.LocalTerm.proof

end PlanarDrift
