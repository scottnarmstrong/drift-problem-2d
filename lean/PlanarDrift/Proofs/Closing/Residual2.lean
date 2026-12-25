module

public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Elliptic2
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Residual1
public import PlanarDrift.Proofs.Elliptic.GaugeNorms.Affine
public import PlanarDrift.Proofs.Residual.Comparison.Alpha
public import PlanarDrift.Proofs.Residual.Comparison.Field
public import PlanarDrift.Proofs.Residual.Comparison.MeanValue
public import PlanarDrift.Proofs.Residual.Comparison.QuotientMean
public import PlanarDrift.Proofs.Residual.Comparison.Unique
public import PlanarDrift.Statements.Residual.Comparison

/-! The statements of `Statements/Residual`, part 2, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Residual.QuotientMean.proof : Residual.QuotientMean.Stmt :=
  _root_.PlanarDrift.Residual.QuotientMean.proof_of Gauge.Affine.proof Gauge.Density.proof
    Gauge.Residual.proof Gauge.Divergence.proof Gauge.Current.proof CG.Affine.proof TK.Ratio.proof
    TK.Harmonic.proof Residual.MeanValue.proof

theorem Residual.Alpha.proof : Residual.Alpha.Stmt :=
  _root_.PlanarDrift.Residual.Alpha.proof_of Gauge.Affine.proof Gauge.Density.proof
    Gauge.Residual.proof Gauge.Divergence.proof Gauge.Current.proof Residual.Matched.proof
    Residual.QuotientMean.proof Residual.QuotientProducts.proof

theorem Residual.ComparisonDensity.proof : Residual.ComparisonDensity.Stmt :=
  _root_.PlanarDrift.Residual.ComparisonDensity.proof_of Gauge.Affine.proof Gauge.Density.proof
    Gauge.Residual.proof Gauge.Divergence.proof Gauge.Current.proof Residual.Alpha.proof

theorem Residual.ComparisonField.proof : Residual.ComparisonField.Stmt :=
  _root_.PlanarDrift.Residual.ComparisonField.proof_of Gauge.Affine.proof Gauge.Density.proof
    Gauge.Residual.proof Gauge.Divergence.proof Gauge.Current.proof Residual.Flux.proof
    Residual.Identity.proof Residual.QuotientField.proof Residual.Alpha.proof

theorem Residual.ComparisonSize.proof : Residual.ComparisonSize.Stmt :=
  _root_.PlanarDrift.Residual.ComparisonSize.proof_of Residual.ComparisonField.proof

theorem Residual.Unique.proof : Residual.Unique.Stmt :=
  _root_.PlanarDrift.Residual.Unique.proof_of Gauge.Affine.proof Gauge.Density.proof
    Gauge.Residual.proof Gauge.Divergence.proof Gauge.Current.proof Residual.Flux.proof
    Residual.Identity.proof Residual.Matched.proof Residual.QuotientMean.proof
    Residual.QuotientField.proof

end PlanarDrift
