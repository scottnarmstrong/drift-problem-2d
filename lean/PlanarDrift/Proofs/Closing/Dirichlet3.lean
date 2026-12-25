module

public import PlanarDrift.Proofs.Closing.Flow4
public import PlanarDrift.Proofs.Good.AssemblyProbability
public import PlanarDrift.Proofs.Good.Squares.Tail
public import PlanarDrift.Statements.Good.Squares

/-! The statements of `Statements/Good`, part 3, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Good.Probability.proof : Good.Probability.Stmt :=
  Good.Probability.proof_of Good.ProbabilityTail.proof Flow.Running.proof

end PlanarDrift
