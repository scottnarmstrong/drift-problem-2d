module

public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Model2
public import PlanarDrift.Proofs.Elliptic.SmallA.Diffusivity
public import PlanarDrift.Proofs.Flow.Bonds.FreeBond
public import PlanarDrift.Proofs.Flow.Bonds.MeanBond
public import PlanarDrift.Proofs.Flow.Bonds.MeanSum
public import PlanarDrift.Proofs.Flow.Clusters.ChainBound
public import PlanarDrift.Proofs.Flow.Clusters.Isolated
public import PlanarDrift.Proofs.Flow.Clusters.Pairings
public import PlanarDrift.Proofs.Flow.Clusters.Sums
public import PlanarDrift.Proofs.Flow.CouplingA.FourDifference
public import PlanarDrift.Proofs.Flow.CouplingA.FourShort
public import PlanarDrift.Proofs.Flow.CouplingA.Orders
public import PlanarDrift.Proofs.Flow.CouplingB.FourLong
public import PlanarDrift.Proofs.Flow.CouplingB.LongBond
public import PlanarDrift.Proofs.Flow.Diffusivity.Assembly
public import PlanarDrift.Proofs.Flow.Diffusivity.FourSecond
public import PlanarDrift.Proofs.Flow.Diffusivity.SecondOrders
public import PlanarDrift.Proofs.Flow.FreeSum.FreeSum
public import PlanarDrift.Proofs.Flow.MeanDot.Main
public import PlanarDrift.Proofs.Flow.Moment.Moment
public import PlanarDrift.Proofs.Flow.Series.Modified
public import PlanarDrift.Proofs.Flow.Series.SeriesMean
public import PlanarDrift.Proofs.Flow.Space.Injective
public import PlanarDrift.Proofs.Flow.Space.Maps
public import PlanarDrift.Proofs.Flow.Space.MeanCorrection
public import PlanarDrift.Proofs.Flow.Steps.LengthOne
public import PlanarDrift.Proofs.Flow.Units.Observables
public import PlanarDrift.Proofs.Flow.Units.Units
public import PlanarDrift.Proofs.Model.Resolvent.Unique
public import PlanarDrift.Statements.Flow.Bonds
public import PlanarDrift.Statements.Flow.Clusters
public import PlanarDrift.Statements.Flow.Coupling
public import PlanarDrift.Statements.Flow.Diffusivity
public import PlanarDrift.Statements.Flow.Series
public import PlanarDrift.Statements.Flow.Steps
public import PlanarDrift.Statements.Flow.Units

/-! The statements of `Statements/Flow`, part 1, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Flow.MeanSum.proof : Flow.MeanSum.Stmt :=
  Flow.MeanSum.proof_of Flow.FreeSum.proof

theorem Flow.Moment.proof : Flow.Moment.Stmt :=
  Flow.Moment.proof_of Flow.MeanBond.proof

theorem Flow.SecondOrders.proof : Flow.SecondOrders.Stmt :=
  Flow.SecondOrders.proof_of Flow.MeanBond.proof Flow.MeanDot.proof Flow.MeanSum.proof
    Flow.MeanCorrection.proof

theorem Flow.Diffusivity.proof : Flow.Diffusivity.Stmt :=
  Flow.Diffusivity.proof_of Flow.Moment.proof Flow.SecondOrders.proof Flow.FourSecond.proof
    Flow.MeanSum.proof Flow.MeanCorrection.proof

theorem Flow.FourChain.proof : Flow.FourChain.Stmt :=
  Flow.FourChain.proof_of Flow.MeanCorrection.proof

theorem Flow.FourPairs.proof : Flow.FourPairs.Stmt :=
  Flow.FourPairs.proof_of Flow.MeanCorrection.proof

theorem Flow.Isolated.proof : Flow.Isolated.Stmt :=
  Flow.Isolated.proof_of Flow.MeanCorrection.proof

theorem Flow.FourDifference.proof : Flow.FourDifference.Stmt :=
  Flow.FourDifference.proof_of Flow.MeanBond.proof Flow.MeanDot.proof Flow.MeanSum.proof
    Flow.MeanCorrection.proof Flow.ChainBound.proof Flow.Isolated.proof Flow.ClusterSum.proof
    Flow.FourPairs.proof

theorem Flow.FourLong.proof : Flow.FourLong.Stmt :=
  Flow.FourLong.proof_of Flow.MeanBond.proof Flow.MeanDot.proof Flow.MeanSum.proof

theorem Flow.FourShort.proof : Flow.FourShort.Stmt :=
  Flow.FourShort.proof_of Flow.MeanBond.proof Flow.MeanDot.proof Flow.MeanSum.proof
    Flow.MeanCorrection.proof Flow.ChainBound.proof Flow.Isolated.proof Flow.ClusterSum.proof

theorem Flow.FreeBond.proof : Flow.FreeBond.Stmt :=
  Flow.FreeBond.proof_of Flow.SpaceBasic.proof Flow.SpaceMaps.proof

theorem Flow.LengthOne.proof : Flow.LengthOne.Stmt :=
  Flow.LengthOne.proof_of BC.Diffusivity.proof Resolvent.Unique.proof Gauge.Local.proof
    Model.Continuous.proof

theorem Flow.LongBond.proof : Flow.LongBond.Stmt :=
  Flow.LongBond.proof_of Flow.MeanBond.proof Flow.MeanDot.proof

theorem Flow.Modified.proof : Flow.Modified.Stmt :=
  Flow.Modified.proof_of Flow.FreeBond.proof

theorem Flow.Observables.proof : Flow.Observables.Stmt :=
  Flow.Observables.proof_of Model.Measurable.proof Covariance.Pointwise.proof

theorem Flow.Orders.proof : Flow.Orders.Stmt :=
  Flow.Orders.proof_of Flow.MeanBond.proof Flow.MeanDot.proof Flow.MeanSum.proof
    Flow.MeanCorrection.proof Flow.ChainBound.proof Flow.Isolated.proof Flow.ClusterSum.proof
    Flow.ClusterAll.proof

theorem Flow.SeriesMean.proof : Flow.SeriesMean.Stmt :=
  Flow.SeriesMean.proof_of Flow.FreeBond.proof Flow.MeanBond.proof

theorem Flow.Units.proof : Flow.Units.Stmt :=
  Flow.Units.proof_of Killed.Affine.proof Covariance.Pointwise.proof Model.Measurable.proof

end PlanarDrift
