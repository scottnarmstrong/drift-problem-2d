module

public import PlanarDrift.Proofs.Closing.Model2
public import PlanarDrift.Proofs.Density.Auxiliary.Coupling
public import PlanarDrift.Proofs.Density.Auxiliary.Ring
public import PlanarDrift.Proofs.Density.Averages.KernelSum
public import PlanarDrift.Proofs.Density.Averages.Subdivision
public import PlanarDrift.Proofs.Density.Disk.Moser
public import PlanarDrift.Proofs.Density.Disk.UpperPoint
public import PlanarDrift.Proofs.Density.Neighbors.Radial
public import PlanarDrift.Proofs.Density.Neighbors.RingShift
public import PlanarDrift.Proofs.Density.Shell.Lengths
public import PlanarDrift.Proofs.Density.Shell.Sup
public import PlanarDrift.Proofs.Density.Shell.Weight
public import PlanarDrift.Proofs.Density.Suprema.Affine
public import PlanarDrift.Proofs.Density.Suprema.AverageBound
public import PlanarDrift.Proofs.Density.Suprema.Harnack
public import PlanarDrift.Proofs.Density.Suprema.LocalTerm
public import PlanarDrift.Proofs.Density.Suprema.Measurable
public import PlanarDrift.Proofs.Density.Suprema.Quantities
public import PlanarDrift.Proofs.Density.Suprema.Theta
public import PlanarDrift.Proofs.Density.TileSums.Average
public import PlanarDrift.Proofs.Density.TileSums.Moment
public import PlanarDrift.Proofs.Density.TileSums.Recursion
public import PlanarDrift.Proofs.Good.RatiosA.Density
public import PlanarDrift.Proofs.Good.RatiosA.PotentialMain
public import PlanarDrift.Proofs.Model.Continuity.Positive
public import PlanarDrift.Proofs.Model.KilledA.Kernel
public import PlanarDrift.Proofs.Model.KilledA.Solves
public import PlanarDrift.Proofs.Model.KilledData.Data
public import PlanarDrift.Statements.Density.Auxiliary
public import PlanarDrift.Statements.Density.Averages
public import PlanarDrift.Statements.Density.Disk
public import PlanarDrift.Statements.Density.Neighbors
public import PlanarDrift.Statements.Density.Shell
public import PlanarDrift.Statements.Density.Suprema

/-! The statements of `Statements/Density`, part 1, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Density.AverageBound.proof : Density.AverageBound.Stmt :=
  Density.AverageBound.proof_of Killed.Data.proof

theorem Density.SupMeasurable.proof : Density.SupMeasurable.Stmt :=
  Density.SupMeasurable.proof_of Model.PositiveCompact.proof Killed.Data.proof

theorem Density.HarnackRatio.proof : Density.HarnackRatio.Stmt :=
  Density.HarnackRatio.proof_of Density.SupMeasurable.proof

theorem Density.KernelSum.proof : Density.KernelSum.Stmt :=
  Density.KernelSum.proof_of Density.AverageBound.proof

theorem Density.LocalTerm.proof : Density.LocalTerm.Stmt :=
  Density.LocalTerm.proof_of Killed.Adjoint.proof Killed.Solves.proof Killed.Data.proof
    Killed.Affine.proof Killed.Local.proof Killed.Continuous.proof

theorem Density.Theta.proof : Density.Theta.Stmt :=
  Density.Theta.proof_of Density.HarnackRatio.proof

theorem Density.Moser.proof : Density.Moser.Stmt :=
  Density.Moser.proof_of Killed.Solves.proof Killed.Adjoint.proof Killed.Kernel.proof
    Density.Theta.proof Density.LocalTerm.proof

theorem Density.NeighborSup.proof : Density.NeighborSup.Stmt :=
  Density.NeighborSup.proof_of Density.SupMeasurable.proof

theorem Density.Ring.proof : Density.Ring.Stmt :=
  Density.Ring.proof_of Good.RingDensity.proof Good.RingPotential.proof

theorem Density.RadialAnnulus.proof : Density.RadialAnnulus.Stmt :=
  Density.RadialAnnulus.proof_of Density.Ring.proof Density.NeighborSup.proof
    Density.SolutionRules.proof

theorem Density.RadialCenter.proof : Density.RadialCenter.Stmt :=
  Density.RadialCenter.proof_of Density.Ring.proof Density.NeighborSup.proof
    Density.SolutionRules.proof Density.SmallHarnack.proof

theorem Density.Recursion.proof : Density.Recursion.Stmt :=
  Density.Recursion.proof_of Density.NeighborSup.proof

theorem Density.RingShift.proof : Density.RingShift.Stmt :=
  Density.RingShift.proof_of Density.Ring.proof Density.NeighborSup.proof
    Density.SolutionRules.proof

theorem Density.RingSup.proof : Density.RingSup.Stmt :=
  Density.RingSup.proof_of Density.SupMeasurable.proof

theorem Density.ShellLengths.proof : Density.ShellLengths.Stmt :=
  Density.ShellLengths.proof_of Density.Coupling.proof Density.CouplingLength.proof

theorem Density.ShellSup.proof : Density.ShellSup.Stmt :=
  Density.ShellSup.proof_of Density.Coupling.proof Density.CouplingLength.proof
    Density.RingSup.proof Density.SolutionRules.proof

theorem Density.ShellWeight.proof : Density.ShellWeight.Stmt :=
  Density.ShellWeight.proof_of Density.Ring.proof

theorem Density.Subdivision.proof : Density.Subdivision.Stmt :=
  Density.Subdivision.proof_of Density.AverageBound.proof

theorem Density.TileMoment.proof : Density.TileMoment.Stmt :=
  Density.TileMoment.proof_of Density.NeighborSup.proof Density.RingSup.proof
    Density.LocalTerm.proof Density.RadialCenter.proof

theorem Density.TileAverage.proof : Density.TileAverage.Stmt :=
  Density.TileAverage.proof_of Density.LocalTerm.proof Density.TileMoment.proof

theorem Density.UpperPoint.proof : Density.UpperPoint.Stmt :=
  Density.UpperPoint.proof_of Killed.Solves.proof Killed.Adjoint.proof Killed.Kernel.proof
    Density.Theta.proof Density.LocalTerm.proof Density.Moser.proof

end PlanarDrift
