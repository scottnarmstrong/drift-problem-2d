module

public import PlanarDrift.Proofs.Closing.Dirichlet1
public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Elliptic2
public import PlanarDrift.Proofs.Closing.Excess1
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Density.Suprema.Affine
public import PlanarDrift.Proofs.Elliptic.Norms.Gradient
public import PlanarDrift.Proofs.Elliptic.Norms.Product
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Changes
public import PlanarDrift.Proofs.Good.AssemblyBasic
public import PlanarDrift.Proofs.Good.AssemblyExit
public import PlanarDrift.Proofs.Good.AssemblyFlatness
public import PlanarDrift.Proofs.Good.AssemblyPotential
public import PlanarDrift.Proofs.Good.AssemblyRatioStep
public import PlanarDrift.Proofs.Good.AssemblyRatios
public import PlanarDrift.Proofs.Good.Exit.Comparison
public import PlanarDrift.Proofs.Good.Exit.Disk
public import PlanarDrift.Proofs.Good.Exit.GaugeEquations
public import PlanarDrift.Proofs.Good.Exit.GaugeProduct
public import PlanarDrift.Proofs.Good.Harnack.Densities
public import PlanarDrift.Proofs.Good.RatiosA.Averages
public import PlanarDrift.Proofs.Good.RatiosA.Density
public import PlanarDrift.Proofs.Good.RatiosB.Ring
public import PlanarDrift.Proofs.Good.Squares.Density
public import PlanarDrift.Proofs.Good.Squares.OfGood
public import PlanarDrift.Statements.Good.Dirichlet
public import PlanarDrift.Statements.Good.Exit
public import PlanarDrift.Statements.Good.Harnack
public import PlanarDrift.Statements.Good.Ratios
public import PlanarDrift.Statements.Good.Squares

/-! The statements of `Statements/Good`, part 2, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Good.OfGood.proof : Good.OfGood.Stmt :=
  Good.OfGood.proof_of Excess.LocalGauge.proof

theorem Good.Averages.proof : Good.Averages.Stmt :=
  Good.Averages.proof_of Good.OfGood.proof Good.AveragesGauged.proof

theorem Good.Densities.proof : Good.Densities.Stmt :=
  Good.Densities.proof_of Good.OfGood.proof Good.HarnackMass.proof Good.PotentialMass.proof
    Good.PotentialExists.proof Good.QuotientComparison.proof Good.GaugeProduct.proof
    Good.GaugeAdjoint.proof Gauge.Density.proof

theorem Good.Dirichlet.proof : Good.Dirichlet.Stmt :=
  Good.Dirichlet.proof_of Good.OfGood.proof Good.DirichletGauged.proof

theorem Good.ExitDensity.proof : Good.ExitDensity.Stmt :=
  Good.ExitDensity.proof_of Good.OfGood.proof Good.DensityNorm.proof Good.PotentialBound.proof
    Good.PotentialOrder.proof Good.PotentialExists.proof Good.GaugeProduct.proof
    Good.GaugeAdjoint.proof

theorem Good.ExitRing.proof : Good.ExitRing.Stmt :=
  Good.ExitRing.proof_of Good.Disk.proof Good.OfGood.proof Good.GaugePrimal.proof
    Good.Dilate.proof Good.DirichletGauged.proof TK.Interior.proof TK.Product.proof
    TK.FunToPos.proof

theorem Good.ExitTime.proof : Good.ExitTime.Stmt :=
  Good.ExitTime.proof_of Good.Disk.proof Good.OfGood.proof Good.GaugePrimal.proof
    Good.Dilate.proof Good.DirichletGauged.proof TK.Interior.proof TK.Product.proof
    TK.FunToPos.proof

theorem Good.Flatness.proof : Good.Flatness.Stmt :=
  Good.Flatness.proof_of Good.OfGood.proof Good.HarnackGauged.proof Good.GaugeProduct.proof
    Good.GaugeAdjoint.proof TK.Harmonic.proof TK.Interior.proof TK.Product.proof TK.FunToPos.proof
    TK.GridChange.proof

theorem Good.Harnack.proof : Good.Harnack.Stmt :=
  Good.Harnack.proof_of Good.OfGood.proof Good.HarnackGauged.proof

theorem Good.HarnackSquare.proof : Good.HarnackSquare.Stmt :=
  Good.HarnackSquare.proof_of Good.Harnack.proof

theorem Good.Ring.proof : Good.Ring.Stmt :=
  Good.Ring.proof_of Good.HarnackGauged.proof Good.RingDensity.proof Good.AveragesGauged.proof
    Density.SolutionRules.proof

theorem Good.RatioStep.proof : Good.RatioStep.Stmt :=
  Good.RatioStep.proof_of Good.OfGood.proof Good.Ring.proof Good.Ranges.proof
    Good.Comparison.proof

theorem Good.Ratios.proof : Good.Ratios.Stmt :=
  Good.Ratios.proof_of Good.RatioStep.proof

end PlanarDrift
