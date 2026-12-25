module

public import PlanarDrift.Proofs.Excess.AssemblyTheorems
public import PlanarDrift.Proofs.Excess.Theorems.DiffusivityChange
public import PlanarDrift.Proofs.Excess.Theorems.Rescale
public import PlanarDrift.Proofs.Model.SetupTransfer
public import PlanarDrift.Proofs.Closing.Dirichlet2
public import PlanarDrift.Proofs.Closing.Excess1
public import PlanarDrift.Proofs.Closing.Excess4
public import PlanarDrift.Proofs.Closing.Flow4
public import PlanarDrift.Proofs.Closing.Flow5
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Process

/-! **The estimate (1.3) and Theorem B** without hypotheses ((1.3), `t.B`): the deduction of
`Proofs/Excess/AssemblyTheorems.lean` and `Proofs/Model/SetupTransfer.lean`, applied to the proofs
of its hypotheses. -/

public section

namespace PlanarDrift

theorem Drift.Limit.proof : Drift.Limit.Stmt :=
  Drift.Limit.proof_of InductionTheorem.proof Flow.Running.proof Flow.Limit.proof

theorem Drift.TheoremB.proof : Drift.TheoremB.Stmt :=
  Drift.TheoremB.proof_of Drift.Limit.proof Drift.GoodSquare.proof Good.Dirichlet.proof
    Drift.ShortLength.proof Drift.DiffusivityChange.proof Drift.Rescale.proof Killed.Data.proof

theorem Drift.SingleScale.proof : Drift.SingleScale.Stmt :=
  Drift.SingleScale.proof_of Drift.TheoremB.proof

theorem SingleScale.proof : SingleScale.Stmt :=
  SingleScale.proof_of Drift.SingleScale.proof Drift.Law.proof Killed.Data.proof

theorem TheoremB.proof : TheoremB.Stmt :=
  TheoremB.proof_of Drift.TheoremB.proof Drift.Law.proof Killed.Data.proof
    Process.ParticleKernel.proof Process.Running.proof

end PlanarDrift
