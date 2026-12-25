module

public import PlanarDrift.Proofs.Elliptic.Harmonic.Sup
public import PlanarDrift.Proofs.Elliptic.Harmonic.Weak
public import PlanarDrift.Proofs.Closing.Elliptic1

/-! The targets `TK.HarmonicWeak` and `TK.HarmonicSup`, Steps 1 and 2 of Proposition 6.9, §6.5,
from the proved statements Proposition 6.4, (6.25) and l.TK.telescope. -/

public section

namespace PlanarDrift

/-- Step 1 of Proposition 6.9, (6.26), §6.5. -/
theorem TK.HarmonicWeak.proof : TK.HarmonicWeak.Stmt :=
  TK.HarmonicWeak.proof_of TK.InteriorEnergy.proof

/-- Step 2 of Proposition 6.9, §6.5. -/
theorem TK.HarmonicSup.proof : TK.HarmonicSup.Stmt :=
  TK.HarmonicSup.proof_of TK.Telescope.proof TK.Dual.proof

end PlanarDrift
