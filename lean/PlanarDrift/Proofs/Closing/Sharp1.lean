module

public import PlanarDrift.Proofs.Bg.CellCover.Cover
public import PlanarDrift.Proofs.Bg.CutOrigin.Main
public import PlanarDrift.Proofs.Bg.DirichletInverse.Main
public import PlanarDrift.Proofs.Bg.FirstEigenvalue.Proof
public import PlanarDrift.Proofs.Bg.LipLayerStrong.Main
public import PlanarDrift.Proofs.Bg.OddTiles.Main
public import PlanarDrift.Proofs.Bg.RiemannSum.Main
public import PlanarDrift.Proofs.Bg.SupTest.Main
public import PlanarDrift.Proofs.Bg.TestLaplacian.Main
public import PlanarDrift.Proofs.Bg.TiltedTails.TiltedTails
public import PlanarDrift.Proofs.Closing.Common
public import PlanarDrift.Proofs.Closing.Dirichlet1
public import PlanarDrift.Proofs.Closing.Dirichlet2
public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Excess1
public import PlanarDrift.Proofs.Closing.Excess2
public import PlanarDrift.Proofs.Closing.Flow4
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Residual1
public import PlanarDrift.Proofs.Closing.Residual3
public import PlanarDrift.Proofs.Closing.Residual4
public import PlanarDrift.Proofs.Good.Exit.GaugeEquations
public import PlanarDrift.Proofs.Good.Unit.DualWeighted
public import PlanarDrift.Proofs.Good.Unit.InteriorUnit
public import PlanarDrift.Proofs.Good.Unit.WeightedUnit
public import PlanarDrift.Proofs.Sharp.Iterated.Blocks
public import PlanarDrift.Proofs.Sharp.Iterated.CovSum
public import PlanarDrift.Proofs.Sharp.Iterated.CovTail
public import PlanarDrift.Proofs.Sharp.Iterated.FarScales
public import PlanarDrift.Proofs.Sharp.Iterated.LocalSums
public import PlanarDrift.Proofs.Sharp.Iterated.Lower
public import PlanarDrift.Proofs.Sharp.Iterated.Main
public import PlanarDrift.Proofs.Sharp.Iterated.MainVariance
public import PlanarDrift.Proofs.Sharp.Iterated.Numbers
public import PlanarDrift.Proofs.Sharp.Iterated.Omitted
public import PlanarDrift.Proofs.Sharp.Iterated.Power
public import PlanarDrift.Proofs.Sharp.Iterated.Strength
public import PlanarDrift.Proofs.Sharp.Iterated.Tails
public import PlanarDrift.Proofs.Sharp.Iterated.Upper
public import PlanarDrift.Proofs.Sharp.Iterated.Variance
public import PlanarDrift.Proofs.Sharp.Iterated.VarianceSum
public import PlanarDrift.Proofs.Sharp.Rate.Bounds
public import PlanarDrift.Proofs.Sharp.Rate.Good
public import PlanarDrift.Proofs.Sharp.Test.FluxCompletion.Main
public import PlanarDrift.Proofs.Sharp.Test.FluxLocal
public import PlanarDrift.Proofs.Sharp.Test.FluxSum
public import PlanarDrift.Proofs.Sharp.Test.Frozen
public import PlanarDrift.Proofs.Sharp.Test.GoodGauge
public import PlanarDrift.Proofs.Sharp.Test.GoodTiles
public import PlanarDrift.Proofs.Sharp.Test.InteriorCompare
public import PlanarDrift.Proofs.Sharp.Test.LeadingMean
public import PlanarDrift.Proofs.Sharp.Test.LocalFlux
public import PlanarDrift.Proofs.Sharp.Test.NumbersProof
public import PlanarDrift.Proofs.Sharp.Test.TileEnergy
public import PlanarDrift.Proofs.Sharp.Test.TrueLeading

/-! The statements of `Statements/Sharp`, and those of `Statements/Good` and `Statements/Bg` which
only Section 13 uses, part 1, without hypotheses: each theorem `X.proof_of` applied to the proofs of
its hypotheses. Among them is the law of the iterated logarithm (Lemma 13.2). -/

public section

namespace PlanarDrift

theorem Bg.FirstEigenvalue.proof : Bg.FirstEigenvalue.Stmt :=
  Bg.FirstEigenvalue.proof_of Bg.DirichletInverse.proof

theorem Bg.SupTest.proof : Bg.SupTest.Stmt :=
  Bg.SupTest.proof_of Bg.TestLaplacian.proof

theorem Good.DualWeighted.proof : Good.DualWeighted.Stmt :=
  Good.DualWeighted.proof_of Bg.LipLayerStrong.proof

theorem Good.WeightedUnit.proof : Good.WeightedUnit.Stmt :=
  Good.WeightedUnit.proof_of Good.DualWeighted.proof

theorem Sharp.CovTail.proof : Sharp.CovTail.Stmt :=
  Sharp.CovTail.proof_of Residual.Params.proof Flow.Displacement.proof

theorem Sharp.Numbers.proof : Sharp.Numbers.Stmt :=
  Sharp.Numbers.proof_of Residual.Params.proof

theorem Sharp.Omitted.proof : Sharp.Omitted.Stmt :=
  Sharp.Omitted.proof_of Sharp.Numbers.proof Residual.LocalField.proof Sharp.LocalSums.proof

theorem Sharp.Strength.proof : Sharp.Strength.Stmt :=
  Sharp.Strength.proof_of Flow.Running.proof

theorem Sharp.VarianceSum.proof : Sharp.VarianceSum.Stmt :=
  Sharp.VarianceSum.proof_of Sharp.Numbers.proof Residual.LocalField.proof
    Residual.LocalShift.proof

theorem Good.DirichletWeighted.proof : Good.DirichletWeighted.Stmt :=
  Good.DirichletWeighted.proof_of Good.OfGood.proof Good.Dilate.proof Good.GaugePrimal.proof
    Good.WeightedUnit.proof

theorem Good.DirichletCompact.proof : Good.DirichletCompact.Stmt :=
  Good.DirichletCompact.proof_of Good.OfGood.proof Good.Dilate.proof Good.GaugePrimal.proof
    Good.WeightedUnit.proof Good.InteriorUnit.proof Bg.CellCover.proof

theorem Sharp.Test.FluxCompletion.proof : Sharp.Test.FluxCompletion.Stmt :=
  Sharp.Test.FluxCompletion.proof_of Excess.LocalGauge.proof Excess.Transfer.proof

theorem Sharp.Test.GoodGauge.proof : Sharp.Test.GoodGauge.Stmt :=
  Sharp.Test.GoodGauge.proof_of Excess.LocalGauge.proof

theorem Sharp.Test.InteriorCompare.proof : Sharp.Test.InteriorCompare.Stmt :=
  Sharp.Test.InteriorCompare.proof_of TK.Interior.proof TK.SourceField.proof

theorem Sharp.Test.LeadingMean.proof : Sharp.Test.LeadingMean.Stmt :=
  Sharp.Test.LeadingMean.proof_of Residual.Params.proof Residual.LocalField.proof
    Residual.Local.proof Model.Continuous.proof

theorem Sharp.Test.LocalFlux.proof : Sharp.Test.LocalFlux.Stmt :=
  Sharp.Test.LocalFlux.proof_of Gauge.NormsMeasurable.proof Model.Continuous.proof
    Residual.GoodMeasurable.proof Excess.LocalGauge.proof Gauge.Affine.proof

theorem Sharp.Test.Numbers.proof : Sharp.Test.Numbers.Stmt :=
  Sharp.Test.Numbers.proof_of Sharp.Numbers.proof

theorem Sharp.Test.TileEnergy.proof : Sharp.Test.TileEnergy.Stmt :=
  Sharp.Test.TileEnergy.proof_of Bg.OddTiles.proof Excess.FluxDefectPair.proof

theorem Sharp.Test.TrueLeading.proof : Sharp.Test.TrueLeading.Stmt :=
  Sharp.Test.TrueLeading.proof_of Residual.Params.proof Residual.Local.proof
    Model.Continuous.proof Gauge.Residual.proof Sharp.PowerSum.proof

theorem Sharp.Blocks.proof : Sharp.Blocks.Stmt :=
  Sharp.Blocks.proof_of Residual.LocalField.proof Sharp.Numbers.proof

theorem Sharp.CovSum.proof : Sharp.CovSum.Stmt :=
  Sharp.CovSum.proof_of Residual.LocalField.proof Residual.Local.proof Residual.SumCov.proof
    Residual.Params.proof Sharp.CovTail.proof

theorem Sharp.FarScales.proof : Sharp.FarScales.Stmt :=
  Sharp.FarScales.proof_of Sharp.Numbers.proof Residual.LocalField.proof

theorem Sharp.Variance.proof : Sharp.Variance.Stmt :=
  Sharp.Variance.proof_of Sharp.Numbers.proof Sharp.VarianceSum.proof Sharp.CovSum.proof
    Sharp.Strength.proof Bg.RiemannSum.proof

theorem Sharp.Bounds.proof : Sharp.Bounds.Stmt :=
  Sharp.Bounds.proof_of Flow.Running.proof Drift.GoodAbove.proof Good.DirichletLarge.proof
    Good.DirichletWeighted.proof Good.DirichletCompact.proof

theorem Sharp.Test.FluxLocal.proof : Sharp.Test.FluxLocal.Stmt :=
  Sharp.Test.FluxLocal.proof_of Sharp.Test.FluxCompletion.proof Sharp.Test.LocalFlux.proof
    Residual.GoodMeasurable.proof

theorem Sharp.Test.FluxSum.proof : Sharp.Test.FluxSum.Stmt :=
  Sharp.Test.FluxSum.proof_of Sharp.Test.Numbers.proof Bg.OddTiles.proof
    Sharp.Test.LocalFlux.proof Sharp.LocalSums.proof

theorem Sharp.Test.Frozen.proof : Sharp.Test.Frozen.Stmt :=
  Sharp.Test.Frozen.proof_of Residual.LocalField.proof Sharp.Test.Numbers.proof
    Sharp.LocalSums.proof

theorem Sharp.Test.GoodTiles.proof : Sharp.Test.GoodTiles.Stmt :=
  Sharp.Test.GoodTiles.proof_of Sharp.Test.Numbers.proof Residual.GoodProb.proof
    Sharp.PowerSum.proof

theorem Sharp.MainVariance.proof : Sharp.MainVariance.Stmt :=
  Sharp.MainVariance.proof_of Sharp.Variance.proof Sharp.Omitted.proof

theorem Sharp.Tails.proof : Sharp.Tails.Stmt :=
  Sharp.Tails.proof_of Sharp.Numbers.proof Bg.TiltedTails.proof Sharp.Blocks.proof
    Sharp.MainVariance.proof

theorem Sharp.IteratedUpper.proof : Sharp.IteratedUpper.Stmt :=
  Sharp.IteratedUpper.proof_of Sharp.PowerSum.proof Sharp.Tails.proof Sharp.MainVariance.proof
    Sharp.Omitted.proof

theorem Sharp.IteratedLower.proof : Sharp.IteratedLower.Stmt :=
  Sharp.IteratedLower.proof_of Sharp.Tails.proof Sharp.MainVariance.proof Sharp.Omitted.proof
    Sharp.FarScales.proof

theorem Sharp.Iterated.proof : Sharp.Iterated.Stmt :=
  Sharp.Iterated.proof_of Sharp.Numbers.proof Sharp.IteratedUpper.proof Sharp.IteratedLower.proof
    Bg.CutOrigin.proof

end PlanarDrift
