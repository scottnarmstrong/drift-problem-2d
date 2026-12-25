module

public import PlanarDrift.Proofs.Elliptic.AssemblyHarmonic
public import PlanarDrift.Proofs.Elliptic.Coarse.Cover
public import PlanarDrift.Proofs.Elliptic.Harmonic.Main
public import PlanarDrift.Proofs.Elliptic.Interior.ContinuousVersion
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Changes
public import PlanarDrift.Statements.Elliptic.Harmonic

/-! The statements of `Statements/Elliptic`, part 2, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem TK.Harmonic.proof : TK.Harmonic.Stmt :=
  TK.Harmonic.proof_of TK.GridChange.proof TK.SquaresCover.proof TK.HarmonicWeak.proof
    TK.HarmonicSup.proof TK.ContinuousVersion.proof

end PlanarDrift
