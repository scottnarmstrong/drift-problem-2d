module

public import PlanarDrift.Proofs.Bg.Dirichlet.Basic
public import PlanarDrift.Proofs.Bg.Dirichlet.Dirichlet
public import PlanarDrift.Proofs.Bg.FracNorms.Duality
public import PlanarDrift.Proofs.Bg.Harmonic.Interior
public import PlanarDrift.Proofs.Bg.Triadic.Cells
public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Elliptic.Coarse.Energy
public import PlanarDrift.Proofs.Elliptic.Coarse.Flux
public import PlanarDrift.Proofs.Elliptic.Coarse.Pairs
public import PlanarDrift.Proofs.Elliptic.Coarse.Square
public import PlanarDrift.Proofs.Elliptic.Coarse.Subadditive
public import PlanarDrift.Proofs.Elliptic.Coarse.Weak
public import PlanarDrift.Proofs.Elliptic.Norms.Dual
public import PlanarDrift.Proofs.Elliptic.Norms.Gradient
public import PlanarDrift.Proofs.Elliptic.Norms.Product
public import PlanarDrift.Proofs.Excess.AssemblyContraction
public import PlanarDrift.Proofs.Excess.Contraction.Block
public import PlanarDrift.Proofs.Excess.Contraction.Close
public import PlanarDrift.Proofs.Excess.Contraction.Replacement
public import PlanarDrift.Proofs.Excess.FluxDefect.ChangeSigma
public import PlanarDrift.Proofs.Excess.FluxDefect.Energy
public import PlanarDrift.Proofs.Excess.FluxDefect.Form
public import PlanarDrift.Proofs.Excess.FluxDefect.Pair
public import PlanarDrift.Proofs.Excess.FluxDefect.Sum
public import PlanarDrift.Proofs.Excess.Proposition.Preliminary
public import PlanarDrift.Proofs.Excess.Theorems.ShortLength
public import PlanarDrift.Proofs.Excess.Transfer.Local
public import PlanarDrift.Proofs.Good.Exit.SupDrift
public import PlanarDrift.Statements.Excess.Contraction
public import PlanarDrift.Statements.Excess.FluxDefect
public import PlanarDrift.Statements.Excess.Proposition
public import PlanarDrift.Statements.Excess.Theorems
public import PlanarDrift.Statements.Excess.Transfer

/-! The statements of `Statements/Excess`, part 1, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Drift.ShortLength.proof : Drift.ShortLength.Stmt :=
  Drift.ShortLength.proof_of Good.SupDrift.proof

theorem Excess.FluxDefectPair.proof : Excess.FluxDefectPair.Stmt :=
  Excess.FluxDefectPair.proof_of CG.Quadratic.proof TK.PairExists.proof TK.PairIdentities.proof
    TK.FluxGradient.proof

theorem Excess.HarmonicReplacement.proof : Excess.HarmonicReplacement.Stmt :=
  Excess.HarmonicReplacement.proof_of TK.Dual.proof TK.WeakNorm.proof TK.NormsDual.proof
    TK.FunToPos.proof TK.Product.proof

theorem Excess.CellPairs.proof : Excess.CellPairs.Stmt :=
  Excess.CellPairs.proof_of Excess.HarmonicReplacement.proof Excess.PairEnergy.proof
    Excess.FluxDefectPair.proof TK.FluxGradient.proof Bg.FracDuality.proof
    Bg.InteriorDerivatives.proof

theorem Excess.Block.proof : Excess.Block.Stmt :=
  Excess.Block.proof_of Excess.CellPairs.proof Excess.PairEnergy.proof Excess.FluxDefectPair.proof
    Excess.FluxDefectTranspose.proof TK.FluxGradient.proof TK.DefectSharp.proof
    TK.PairExists.proof

theorem Excess.ChangeSigma.proof : Excess.ChangeSigma.Stmt :=
  Excess.ChangeSigma.proof_of Bg.WeakSolH10.proof Bg.Dirichlet.proof CG.Quadratic.proof
    TK.PairExists.proof TK.PairIdentities.proof TK.FluxGradient.proof TK.DefectSharp.proof

theorem Excess.Contraction.proof : Excess.Contraction.Stmt :=
  Excess.Contraction.proof_of Bg.Cells.proof Excess.Block.proof

theorem Excess.FluxDefectAffine.proof : Excess.FluxDefectAffine.Stmt :=
  Excess.FluxDefectAffine.proof_of Bg.WeakSolH10.proof CG.Quadratic.proof TK.PairExists.proof
    TK.PairIdentities.proof TK.FluxGradient.proof

theorem Excess.FluxDefectForm.proof : Excess.FluxDefectForm.Stmt :=
  Excess.FluxDefectForm.proof_of CG.Quadratic.proof

theorem Excess.FluxDefectSum.proof : Excess.FluxDefectSum.Stmt :=
  Excess.FluxDefectSum.proof_of CG.Quadratic.proof CG.Square.proof CG.Subadditive.proof

theorem Excess.LocalGauge.proof : Excess.LocalGauge.Stmt :=
  Excess.LocalGauge.proof_of Gauge.Density.proof Gauge.Residual.proof Gauge.Divergence.proof
    Gauge.Current.proof

theorem Excess.Preliminary.proof : Excess.Preliminary.Stmt :=
  Excess.Preliminary.proof_of Excess.LocalGauge.proof

theorem Excess.SameEnergy.proof : Excess.SameEnergy.Stmt :=
  Excess.SameEnergy.proof_of Bg.WeakSolH10.proof

end PlanarDrift
