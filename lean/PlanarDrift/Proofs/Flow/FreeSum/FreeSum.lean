module

public import PlanarDrift.Proofs.Flow.FreeSum.Main
public import PlanarDrift.Proofs.Flow.Bonds.FreeBond
public import PlanarDrift.Proofs.Flow.Space.Maps
public import PlanarDrift.Proofs.Flow.Space.Torus

/-! `Flow.FreeSum.Stmt` (§7.3), from the proofs of its inputs. -/

public section

namespace PlanarDrift

theorem Flow.FreeSum.proof : Flow.FreeSum.Stmt :=
  Flow.FreeSum.proof_of Flow.SpaceBasic.proof Flow.SpaceMaps.proof Flow.Torus.proof
    (Flow.FreeBond.proof_of Flow.SpaceBasic.proof Flow.SpaceMaps.proof)

end PlanarDrift
