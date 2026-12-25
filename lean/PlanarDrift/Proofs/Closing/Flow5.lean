module

public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Flow2
public import PlanarDrift.Proofs.Closing.Flow3
public import PlanarDrift.Proofs.Flow.LimitProof.Main
public import PlanarDrift.Proofs.Flow.StepThree.Main
public import PlanarDrift.Proofs.Flow.StepThree.Middle
public import PlanarDrift.Statements.Flow.Limit

/-! The statements of `Statements/Flow`, part 5, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Flow.Middle.proof : Flow.Middle.Stmt :=
  Flow.Middle.proof_of Flow.DiffusivitySharp.proof

theorem Flow.StepThree.proof : Flow.StepThree.Stmt :=
  Flow.StepThree.proof_of Flow.DiffusivityThree.proof Flow.DiffusivitySharp.proof

theorem Flow.Limit.proof : Flow.Limit.Stmt :=
  Flow.Limit.proof_of Flow.StepThree.proof Flow.Middle.proof BC.SmallLengths.proof

end PlanarDrift
