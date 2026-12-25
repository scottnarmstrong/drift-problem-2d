module

public import PlanarDrift.Proofs.Model.Resolvent.Unique
public import PlanarDrift.Proofs.Model.Continuity.Fields
public import PlanarDrift.Proofs.Model.Continuity.Measurable
public import PlanarDrift.Proofs.Closing.Model1

/-! `Model.Continuous` and `Model.Measurable` (`u.model`) for the targets of `Excess.Mean`, §12.4:
the landed proofs `proof_of` applied to the landed proofs of their inputs. -/

public section

namespace PlanarDrift.ExcMean

/-- `Model.Continuous`, with its inputs supplied. -/
theorem continuous_fields_drift : Model.Continuous.Stmt :=
  Model.Continuous.proof_of Resolvent.Kernel.proof Resolvent.Law.proof Resolvent.Solves.proof
    Resolvent.Unique.proof Gauge.Duality.proof Gauge.Density.proof Gauge.Residual.proof

/-- `Model.Measurable` for the space of the drifts, with its input supplied. -/
theorem measurable_kernels : Model.Measurable.Stmt.{0} :=
  Model.Measurable.proof_of Resolvent.Born.proof

end PlanarDrift.ExcMean
