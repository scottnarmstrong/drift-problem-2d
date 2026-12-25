module

public import PlanarDrift.Proofs.Excess.Transfer.Ratio
public import PlanarDrift.Proofs.Closing.Elliptic2

/-! `Excess.QuotientStep` and `Excess.GaugeRatio` without hypotheses, Step 1 of Lemma 12.3,
§12.3. -/

public section

namespace PlanarDrift

/-- (12.16), §12.3. -/
theorem Excess.QuotientStep.proof : Excess.QuotientStep.Stmt :=
  Excess.QuotientStep.proof_of TK.Harmonic.proof

/-- (12.15), §12.3. -/
theorem Excess.GaugeRatio.proof : Excess.GaugeRatio.Stmt :=
  Excess.GaugeRatio.proof_of Excess.QuotientStep.proof

end PlanarDrift
