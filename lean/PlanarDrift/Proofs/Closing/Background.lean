module

public import PlanarDrift.Proofs.Bg.Harnack.Main
public import PlanarDrift.Proofs.Bg.Hoelder.SobolevW11
public import PlanarDrift.Proofs.Bg.Products.Div
public import PlanarDrift.Proofs.Bg.Products.Mul
public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Bg.SpacesNew.Chain
public import PlanarDrift.Proofs.Bg.SpacesNew.Sandwich
public import PlanarDrift.Statements.Bg.Products
public import PlanarDrift.Statements.Bg.Regularity

/-! The statements of `Statements/Bg`, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Bg.H1Mul.proof : Bg.H1Mul.Stmt :=
  Bg.H1Mul.proof_of Bg.H1Cutoff.proof

theorem Bg.H10Mul.proof : Bg.H10Mul.Stmt :=
  Bg.H10Mul.proof_of Bg.WeakGradUnique.proof Bg.PositivePart.proof Bg.H10Sandwich.proof
    Bg.H1Mul.proof

theorem Bg.H1Div.proof : Bg.H1Div.Stmt :=
  Bg.H1Div.proof_of Bg.WeakGradUnique.proof Bg.H1Restrict.proof Bg.PositivePart.proof
    Bg.H10Sandwich.proof Bg.H1Chain.proof Bg.H1Mul.proof

theorem Bg.Harnack.proof : Bg.Harnack.Stmt :=
  Bg.Harnack.proof_of Bg.SobolevW11.proof

end PlanarDrift
