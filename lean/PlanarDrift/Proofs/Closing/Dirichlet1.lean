module

public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Elliptic.GaugeNorms.Affine
public import PlanarDrift.Proofs.Elliptic.Norms.Gradient
public import PlanarDrift.Proofs.Elliptic.Norms.Product
public import PlanarDrift.Proofs.Good.AssemblyBasic
public import PlanarDrift.Proofs.Good.AssemblyDirichlet
public import PlanarDrift.Proofs.Good.AssemblyHarnack
public import PlanarDrift.Proofs.Good.AssemblyMass
public import PlanarDrift.Proofs.Good.Dirichlet.Energy
public import PlanarDrift.Proofs.Good.Dirichlet.Local
public import PlanarDrift.Proofs.Good.Dirichlet.Pairing
public import PlanarDrift.Proofs.Good.Exit.Comparison
public import PlanarDrift.Proofs.Good.Exit.Dilate
public import PlanarDrift.Proofs.Good.Exit.GaugeEquations
public import PlanarDrift.Proofs.Good.Exit.GaugeProduct
public import PlanarDrift.Proofs.Good.Exit.WeightedDrift
public import PlanarDrift.Proofs.Good.Harnack.Chain
public import PlanarDrift.Proofs.Good.Potentials.Bound
public import PlanarDrift.Proofs.Good.Potentials.Dirichlet
public import PlanarDrift.Proofs.Good.Potentials.LevelSet
public import PlanarDrift.Proofs.Good.Potentials.Mass
public import PlanarDrift.Proofs.Good.Potentials.Order
public import PlanarDrift.Proofs.Good.RatiosA.FluxH1
public import PlanarDrift.Proofs.Good.RatiosB.Ranges
public import PlanarDrift.Proofs.Good.Squares.Density
public import PlanarDrift.Proofs.Good.Squares.Residual
public import PlanarDrift.Proofs.Model.KilledA.Solves
public import PlanarDrift.Statements.Good.Dirichlet
public import PlanarDrift.Statements.Good.Gauge
public import PlanarDrift.Statements.Good.Harnack
public import PlanarDrift.Statements.Good.Potentials
public import PlanarDrift.Statements.Good.Ratios

/-! The statements of `Statements/Good`, part 1, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Good.Dilate.proof : Good.Dilate.Stmt :=
  Good.Dilate.proof_of CG.Affine.proof

theorem Good.DirichletGauged.proof : Good.DirichletGauged.Stmt :=
  Good.DirichletGauged.proof_of Good.Dilate.proof Good.GaugePrimal.proof Good.WhitneyLocal.proof
    Good.WhitneyPairing.proof Good.DirichletEnergy.proof TK.Product.proof TK.FunToPos.proof

theorem Good.DirichletSquare.proof : Good.DirichletSquare.Stmt :=
  Good.DirichletSquare.proof_of Good.ResidualNorms.proof

theorem Good.LevelSet.proof : Good.LevelSet.Stmt :=
  Good.LevelSet.proof_of Good.QuotientComparison.proof

theorem Good.PotentialExists.proof : Good.PotentialExists.Stmt :=
  Good.PotentialExists.proof_of Good.QuotientComparison.proof Good.GaugeProduct.proof
    Good.GaugeAdjoint.proof Killed.Adjoint.proof

theorem Good.PotentialBound.proof : Good.PotentialBound.Stmt :=
  Good.PotentialBound.proof_of Good.ResidualNorms.proof

theorem Good.PotentialOrder.proof : Good.PotentialOrder.Stmt :=
  Good.PotentialOrder.proof_of Good.QuotientComparison.proof

theorem Good.UnitSolution.proof : Good.UnitSolution.Stmt :=
  Good.UnitSolution.proof_of Good.PotentialExists.proof Good.PotentialBound.proof
    Good.ResidualNorms.proof

theorem Good.PotentialMass.proof : Good.PotentialMass.Stmt :=
  Good.PotentialMass.proof_of Good.PotentialExists.proof Good.PotentialBound.proof
    Good.PotentialOrder.proof Good.UnitSolution.proof Good.DirichletSquare.proof
    Good.QuotientComparison.proof Good.DensityNorm.proof

theorem Good.HarnackMass.proof : Good.HarnackMass.Stmt :=
  Good.HarnackMass.proof_of Good.UnitSolution.proof Good.LevelSet.proof Good.PotentialMass.proof
    Good.PotentialExists.proof Good.QuotientComparison.proof

theorem Good.HarnackGauged.proof : Good.HarnackGauged.Stmt :=
  Good.HarnackGauged.proof_of Good.Smaller.proof Good.HarnackMass.proof Good.Chain.proof
    Good.GaugeProduct.proof Good.GaugeAdjoint.proof

theorem Good.Ranges.proof : Good.Ranges.Stmt :=
  Good.Ranges.proof_of Good.FluxH1.proof

theorem Good.WeightedDrift.proof : Good.WeightedDrift.Stmt :=
  Good.WeightedDrift.proof_of TK.WeightedDrift.proof

end PlanarDrift
