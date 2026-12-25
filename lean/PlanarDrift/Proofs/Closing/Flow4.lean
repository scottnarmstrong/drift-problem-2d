module

public import PlanarDrift.Proofs.Closing.Flow1
public import PlanarDrift.Proofs.Closing.Flow2
public import PlanarDrift.Proofs.Closing.Flow3
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Model2
public import PlanarDrift.Proofs.Flow.AssemblyDisplacement
public import PlanarDrift.Proofs.Flow.AssemblyFlow
public import PlanarDrift.Proofs.Flow.AssemblySteps
public import PlanarDrift.Proofs.Flow.Close
public import PlanarDrift.Proofs.Flow.Comparison.Assembly
public import PlanarDrift.Proofs.Flow.Space.Corrections
public import PlanarDrift.Proofs.Flow.Units.Anchor
public import PlanarDrift.Statements.Flow.Comparison
public import PlanarDrift.Statements.Flow.Corrections
public import PlanarDrift.Statements.Flow.Main
public import PlanarDrift.Statements.Flow.Steps

/-! The statements of `Statements/Flow`, part 4, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Flow.Corrections.proof : Flow.Corrections.Stmt :=
  Flow.Corrections.proof_of Killed.Continuous.proof

theorem Flow.Comparison.proof : Flow.Comparison.Stmt :=
  Flow.Comparison.proof_of Model.Measurable.proof Flow.Observables.proof Flow.Corrections.proof
    Flow.Modified.proof Flow.Close.proof Flow.Far.proof

theorem Flow.Short.proof : Flow.Short.Stmt :=
  Flow.Short.proof_of Flow.LengthOne.proof Flow.Comparison.proof Flow.FreeBond.proof
    Flow.Coupling.proof Flow.Diffusivity.proof Flow.Anchor.proof Flow.Units.proof

theorem Flow.Step.proof : Flow.Step.Stmt :=
  Flow.Step.proof_of Flow.Comparison.proof Flow.FreeBond.proof Flow.Coupling.proof
    Flow.Diffusivity.proof Flow.Anchor.proof Flow.Units.proof

theorem Flow.Running.proof : Flow.Running.Stmt :=
  Flow.Running.proof_of Flow.LengthOne.proof Flow.Short.proof Flow.Step.proof
    _root_.PlanarDrift.Running.proof

theorem Flow.Displacement.proof : Flow.Displacement.Stmt :=
  Flow.Displacement.proof_of Flow.Escape.proof Flow.Running.proof Flow.Anchor.proof
    Flow.Units.proof

end PlanarDrift
