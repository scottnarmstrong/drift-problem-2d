module

public import PlanarDrift.Proofs.Bg.Prob.ExpHolder
public import PlanarDrift.Proofs.Closing.Density1
public import PlanarDrift.Proofs.Closing.Density2
public import PlanarDrift.Proofs.Closing.Density3
public import PlanarDrift.Proofs.Closing.Dirichlet2
public import PlanarDrift.Proofs.Closing.Dirichlet3
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Density.AssemblyDensity
public import PlanarDrift.Proofs.Density.AssemblyMoments
public import PlanarDrift.Proofs.Density.AssemblyNeighbors
public import PlanarDrift.Proofs.Density.AssemblyShell
public import PlanarDrift.Proofs.Density.AssemblySquares
public import PlanarDrift.Proofs.Density.Auxiliary.Coupling
public import PlanarDrift.Proofs.Density.Auxiliary.GoodScale
public import PlanarDrift.Proofs.Density.Averages.Averages
public import PlanarDrift.Proofs.Density.Averages.GoodAverage
public import PlanarDrift.Proofs.Density.Averages.Holder
public import PlanarDrift.Proofs.Density.Averages.PointGauge
public import PlanarDrift.Proofs.Density.Disk.PointUpper
public import PlanarDrift.Proofs.Density.Disk.ThetaMoments
public import PlanarDrift.Proofs.Density.LogOctave.Main
public import PlanarDrift.Proofs.Density.Lower.PointLower
public import PlanarDrift.Proofs.Density.Lower.Trials
public import PlanarDrift.Proofs.Density.Lower.Tube
public import PlanarDrift.Proofs.Density.Shell.Event
public import PlanarDrift.Proofs.Density.Shell.LogDensity
public import PlanarDrift.Proofs.Density.Shell.Mean
public import PlanarDrift.Proofs.Density.ShellB.Center
public import PlanarDrift.Proofs.Density.ShellB.Octaves
public import PlanarDrift.Proofs.Density.Suprema.Affine
public import PlanarDrift.Proofs.Density.Suprema.Harnack
public import PlanarDrift.Proofs.Density.TileSums.Prob
public import PlanarDrift.Proofs.Model.KilledA.Solves
public import PlanarDrift.Statements.Density.Auxiliary
public import PlanarDrift.Statements.Density.Averages
public import PlanarDrift.Statements.Density.Disk
public import PlanarDrift.Statements.Density.Main
public import PlanarDrift.Statements.Density.Neighbors
public import PlanarDrift.Statements.Density.Octave
public import PlanarDrift.Statements.Density.Shell

/-! The statements of `Statements/Density`, part 4, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Density.LowerTube.proof : Density.LowerTube.Stmt :=
  Density.LowerTube.proof_of Good.Probability.proof

theorem Density.GoodScale.proof : Density.GoodScale.Stmt :=
  Density.GoodScale.proof_of Good.Probability.proof

theorem Density.TypicalProb.proof : Density.TypicalProb.Stmt :=
  Density.TypicalProb.proof_of Density.GoodScale.proof Density.TileAverage.proof
    Density.LocalTerm.proof

theorem Density.Neighbors.proof : Density.Neighbors.Stmt :=
  Density.Neighbors.proof_of Density.Recursion.proof Density.TypicalBound.proof
    Density.TypicalProb.proof Density.NeighborSup.proof

theorem Density.LogDensity.proof : Density.LogDensity.Stmt :=
  Density.LogDensity.proof_of Good.ExitDensity.proof Good.Densities.proof Killed.Adjoint.proof
    Gauge.Density.proof Density.GoodScale.proof

theorem Density.LogOctave.proof : Density.LogOctave.Stmt :=
  Density.LogOctave.proof_of Density.GoodScale.proof

theorem Density.ShellEvent.proof : Density.ShellEvent.Stmt :=
  Density.ShellEvent.proof_of Density.Coupling.proof Density.CouplingLength.proof
    Density.Ring.proof Density.ShellWeight.proof Density.LocalTerm.proof Density.TileMoment.proof
    Density.TileAverage.proof Density.Neighbors.proof Good.Ratios.proof
    Density.SolutionRules.proof Good.Densities.proof Density.SmallAverage.proof
    Gauge.Density.proof Density.GoodScale.proof Density.LogDensity.proof Density.LogOctave.proof

theorem Density.ShellMean.proof : Density.ShellMean.Stmt :=
  Density.ShellMean.proof_of Density.Coupling.proof Density.CouplingLength.proof
    Density.Ring.proof Density.ShellWeight.proof Density.LocalTerm.proof Density.TileMoment.proof
    Density.Neighbors.proof Model.Continuous.proof Gauge.Affine.proof

theorem Density.ShellOctaves.proof : Density.ShellOctaves.Stmt :=
  Density.ShellOctaves.proof_of Density.ShellLengths.proof Density.ShellWeight.proof
    Density.LocalTerm.proof Model.Continuous.proof Density.GoodScale.proof Good.Harnack.proof

theorem Density.Shell.proof : Density.Shell.Stmt :=
  Density.Shell.proof_of Density.ShellEvent.proof Density.ShellMean.proof Density.ShellAgree.proof
    Density.ShellSecond.proof Density.ShellOctaves.proof Density.ShellSup.proof
    Density.ShellLengths.proof Density.RadialAnnulus.proof Density.Neighbors.proof

theorem Density.Center.proof : Density.Center.Stmt :=
  Density.Center.proof_of Density.Shell.proof Density.ShellSup.proof Density.ShellLengths.proof
    Density.RadialAnnulus.proof Density.RadialCenter.proof Density.Neighbors.proof
    Density.SupMeasurable.proof Density.RingSup.proof

theorem Density.Oscillation.proof : Density.Oscillation.Stmt :=
  Density.Oscillation.proof_of Density.Center.proof Density.Neighbors.proof
    Density.RingShift.proof Density.RingSup.proof Density.SolutionRules.proof
    Density.SmallHarnack.proof Density.HarnackRatio.proof Bg.ExpHolder.proof

theorem Density.ThetaMoments.proof : Density.ThetaMoments.Stmt :=
  Density.ThetaMoments.proof_of Density.Oscillation.proof Density.HarnackRatio.proof
    Density.Theta.proof

theorem Density.Trials.proof : Density.Trials.Stmt :=
  Density.Trials.proof_of Density.LowerTube.proof Density.ThetaMoments.proof

theorem Density.PointLower.proof : Density.PointLower.Stmt :=
  Density.PointLower.proof_of Density.Trials.proof

theorem Density.GoodAverage.proof : Density.GoodAverage.Stmt :=
  Density.GoodAverage.proof_of Good.Probability.proof Density.PointLower.proof
    Model.Continuous.proof

theorem Density.Averages.proof : Density.Averages.Stmt :=
  Density.Averages.proof_of Density.Subdivision.proof Density.GoodAverage.proof
    Density.AverageBound.proof

theorem Density.PointUpper.proof : Density.PointUpper.Stmt :=
  Density.PointUpper.proof_of Density.UpperPoint.proof Density.ThetaMoments.proof
    Density.MassBall.proof Density.Theta.proof

theorem Density.PointGauge.proof : Density.PointGauge.Stmt :=
  Density.PointGauge.proof_of Density.KernelSum.proof Density.PointUpper.proof
    Density.Averages.proof Density.AverageBound.proof Model.Continuous.proof

theorem Density.Moments.proof : Density.Moments.Stmt :=
  Density.Moments.proof_of Density.PointUpper.proof Density.PointLower.proof
    Density.PointGauge.proof Density.ResidualHolder.proof Model.Continuous.proof

theorem Density.Squares.proof : Density.Squares.Stmt :=
  Density.Squares.proof_of Density.Moments.proof Model.Continuous.proof Gauge.Density.proof

end PlanarDrift
