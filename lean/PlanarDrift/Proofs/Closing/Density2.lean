module

public import PlanarDrift.Proofs.Closing.Density1
public import PlanarDrift.Proofs.Closing.Excess1
public import PlanarDrift.Proofs.Density.Auxiliary.SmallAverage
public import PlanarDrift.Proofs.Density.ShellB.Agree
public import PlanarDrift.Proofs.Good.RatiosA.Density
public import PlanarDrift.Statements.Density.Auxiliary
public import PlanarDrift.Statements.Density.Shell

/-! The statements of `Statements/Density`, part 2, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Density.ShellAgree.proof : Density.ShellAgree.Stmt :=
  Density.ShellAgree.proof_of Density.ShellLengths.proof Density.ShellWeight.proof
    Density.LocalTerm.proof

theorem Density.SmallAverage.proof : Density.SmallAverage.Stmt :=
  Density.SmallAverage.proof_of Excess.LocalGauge.proof Good.RingDensity.proof

end PlanarDrift
