module

public import PlanarDrift.Proofs.Bg.DilateEigenvalue.Main
public import PlanarDrift.Proofs.Bg.TestLaplacian.Main
public import PlanarDrift.Proofs.Closing.Common
public import PlanarDrift.Proofs.Closing.Excess1
public import PlanarDrift.Proofs.Closing.Flow4
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Process
public import PlanarDrift.Proofs.Closing.Sharp1
public import PlanarDrift.Proofs.Model.KilledData.Data
public import PlanarDrift.Proofs.Model.MainTransfer
public import PlanarDrift.Proofs.Sharp.Rate.DilateNet
public import PlanarDrift.Proofs.Sharp.Rate.Dyadic
public import PlanarDrift.Proofs.Sharp.Rate.Main
public import PlanarDrift.Proofs.Sharp.Rate.RateDilate
public import PlanarDrift.Proofs.Sharp.Rate.RateNumbers
public import PlanarDrift.Proofs.Sharp.Rate.Unit
public import PlanarDrift.Proofs.Sharp.Test.CorrectedSum
public import PlanarDrift.Proofs.Sharp.Test.Deterministic
public import PlanarDrift.Proofs.Sharp.Test.FluxUnits
public import PlanarDrift.Proofs.Sharp.Test.GaugedEquation
public import PlanarDrift.Proofs.Sharp.Test.Main
public import PlanarDrift.Proofs.Sharp.Test.Split
public import PlanarDrift.Proofs.Sharp.Test.TestOperator
public import PlanarDrift.Proofs.Sharp.Test.TileFlux

/-! **Theorem C** without hypotheses (`t.C`, §13.3), with Lemma 13.1 and the main theorems
together: each theorem `X.proof_of` applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Sharp.Test.Split.proof : Sharp.Test.Split.Stmt :=
  Sharp.Test.Split.proof_of Sharp.Test.InteriorCompare.proof

theorem Sharp.Test.TileFlux.proof : Sharp.Test.TileFlux.Stmt :=
  Sharp.Test.TileFlux.proof_of Excess.FluxDefectPair.proof

theorem Sharp.Test.Deterministic.proof : Sharp.Test.Deterministic.Stmt :=
  Sharp.Test.Deterministic.proof_of Sharp.Test.Split.proof Sharp.Test.TileFlux.proof
    Sharp.Test.CorrectedSum.proof

theorem Sharp.Test.proof : Sharp.Test.Stmt :=
  Sharp.Test.proof_of Sharp.Test.Numbers.proof Sharp.Test.GoodGauge.proof
    Sharp.Test.GoodTiles.proof Sharp.Test.GaugedEquation.proof Sharp.Test.Deterministic.proof
    Sharp.Test.FluxUnits.proof Sharp.Test.FluxLocal.proof Sharp.Test.FluxSum.proof
    Sharp.Test.TestOperator.proof Sharp.Test.TrueLeading.proof Sharp.Test.LeadingMean.proof
    Sharp.Test.Frozen.proof

theorem Sharp.Dyadic.proof : Sharp.Dyadic.Stmt :=
  Sharp.Dyadic.proof_of Sharp.Test.proof Sharp.Iterated.proof Sharp.RateNumbers.proof

theorem Sharp.RateUnit.proof : Sharp.RateUnit.Stmt :=
  Sharp.RateUnit.proof_of Sharp.Dyadic.proof Sharp.Bounds.proof Sharp.DilateNet.proof
    Bg.TestLaplacian.proof Bg.SupTest.proof Bg.FirstEigenvalue.proof

theorem Sharp.Rate.proof : Sharp.Rate.Stmt :=
  Sharp.Rate.proof_of Sharp.RateUnit.proof Sharp.RateDilate.proof Bg.DilateEigenvalue.proof
    Bg.FirstEigenvalue.proof

theorem Drift.MainTheorems.proof : Drift.MainTheorems.Stmt :=
  Drift.MainTheorems.proof_of Drift.Common.proof Sharp.Rate.proof Bg.FirstEigenvalue.proof

theorem MainTheorems.proof : MainTheorems.Stmt :=
  MainTheorems.proof_of Drift.MainTheorems.proof Drift.Law.proof Killed.Data.proof
    Process.ParticleKernel.proof Process.Running.proof

theorem TheoremC.proof : TheoremC.Stmt :=
  TheoremC.proof_of MainTheorems.proof

end PlanarDrift
