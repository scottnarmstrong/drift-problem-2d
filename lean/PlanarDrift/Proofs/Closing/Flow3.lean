module

public import PlanarDrift.Proofs.Closing.Flow2
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Model2
public import PlanarDrift.Proofs.Flow.Comparison.FarMain
public import PlanarDrift.Proofs.Flow.DiffusivityThree.Assembly
public import PlanarDrift.Proofs.Flow.FourAlternating.FourAlternating
public import PlanarDrift.Proofs.Flow.FourReturn.Main
public import PlanarDrift.Proofs.Flow.FourSplit.FourBlocks
public import PlanarDrift.Proofs.Flow.FourSplit.FourSplit
public import PlanarDrift.Proofs.Flow.FreeTaylor.MeanMoment
public import PlanarDrift.Proofs.Flow.MeanShort.Main
public import PlanarDrift.Proofs.Flow.PairThree.Main
public import PlanarDrift.Proofs.Flow.PairThree.Step
public import PlanarDrift.Proofs.Flow.ShortBond.ShortBond
public import PlanarDrift.Proofs.Flow.Square.Escape
public import PlanarDrift.Proofs.Flow.Square.Markov
public import PlanarDrift.Proofs.Flow.Square.Moments
public import PlanarDrift.Proofs.Flow.Square.Percolation
public import PlanarDrift.Proofs.Model.KilledA.Solves
public import PlanarDrift.Proofs.Model.Resolvent.Kernel
public import PlanarDrift.Statements.Flow.Comparison
public import PlanarDrift.Statements.Flow.Escape
public import PlanarDrift.Statements.Flow.FourStep
public import PlanarDrift.Statements.Flow.ThreeShort

/-! The statements of `Statements/Flow`, part 3, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Flow.PairThree.proof : Flow.PairThree.Stmt :=
  Flow.PairThree.proof_of Flow.ShortBond.proof Flow.MeanShort.proof

theorem Flow.DiffusivityThree.proof : Flow.DiffusivityThree.Stmt :=
  Flow.DiffusivityThree.proof_of Flow.MeanMoment.proof Flow.PairThree.proof Flow.TripleStep.proof
    Flow.FourSplit.proof Flow.FourBlocks.proof Flow.FourReturn.proof Flow.FourAlternating.proof
    Flow.HighOrders.proof

theorem Flow.Markov.proof : Flow.Markov.Stmt :=
  Flow.Markov.proof_of Killed.Solves.proof Killed.Difference.proof Killed.Order.proof

theorem Flow.Percolation.proof : Flow.Percolation.Stmt :=
  Flow.Percolation.proof_of Flow.Exit.proof Killed.Continuous.proof Killed.Order.proof
    Killed.Local.proof

theorem Flow.Escape.proof : Flow.Escape.Stmt :=
  Flow.Escape.proof_of Flow.Markov.proof Flow.Percolation.proof Killed.Order.proof

theorem Flow.Moments.proof : Flow.Moments.Stmt :=
  Flow.Moments.proof_of Flow.Escape.proof Killed.Solves.proof Killed.Order.proof

theorem Flow.Far.proof : Flow.Far.Stmt :=
  Flow.Far.proof_of Model.Measurable.proof Resolvent.Law.proof Killed.Local.proof
    Flow.Escape.proof Flow.Moments.proof

end PlanarDrift
