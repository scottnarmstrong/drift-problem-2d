module

public import PlanarDrift.Proofs.Flow.CloseProb.Main
public import PlanarDrift.Proofs.Flow.ComparisonB.Final

/-! `Flow.Close`, §7.7: the probability part with the
estimate for a fixed drift. -/

public section

namespace PlanarDrift

theorem Flow.Close.proof : Flow.Close.Stmt :=
  Flow.Close.proof_of_closeDet FlowClose.closeDet

end PlanarDrift
