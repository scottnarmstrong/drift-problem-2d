module

public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Elliptic.GaugeNorms.Affine
public import PlanarDrift.Proofs.Residual.Comparison.Equation
public import PlanarDrift.Proofs.Residual.Comparison.Identity
public import PlanarDrift.Proofs.Residual.Comparison.Matched
public import PlanarDrift.Proofs.Residual.Comparison.Products
public import PlanarDrift.Proofs.Residual.LeadingA.Field
public import PlanarDrift.Proofs.Residual.LeadingA.Shift
public import PlanarDrift.Proofs.Residual.Tests.Completion
public import PlanarDrift.Proofs.Residual.Tests.GoodMeasurable
public import PlanarDrift.Statements.Residual.Comparison
public import PlanarDrift.Statements.Residual.Completion
public import PlanarDrift.Statements.Residual.Leading

/-! The statements of `Statements/Residual`, part 1, without hypotheses: each theorem `X.proof_of`
applied to the proofs of its hypotheses. -/

public section

namespace PlanarDrift

theorem Residual.Flux.proof : Residual.Flux.Stmt :=
  _root_.PlanarDrift.Residual.Flux.proof_of Gauge.Affine.proof Gauge.Density.proof
    Gauge.Residual.proof Gauge.Divergence.proof Gauge.Current.proof

theorem Residual.GoodMeasurable.proof : Residual.GoodMeasurable.Stmt :=
  Residual.GoodMeasurable.proof_of Gauge.NormsMeasurable.proof Model.Continuous.proof

theorem Residual.Identity.proof : Residual.Identity.Stmt :=
  _root_.PlanarDrift.Residual.Identity.proof_of Gauge.Affine.proof Gauge.Density.proof
    Gauge.Residual.proof Gauge.Divergence.proof Gauge.Current.proof

theorem Residual.LocalField.proof : Residual.LocalField.Stmt :=
  Residual.LocalField.proof_of Model.Continuous.proof Residual.GoodMeasurable.proof
    Residual.LocalMean.proof

theorem Residual.LocalShift.proof : Residual.LocalShift.Stmt :=
  Residual.LocalShift.proof_of Model.Continuous.proof Residual.GoodMeasurable.proof
    Residual.LocalMean.proof

theorem Residual.Matched.proof : Residual.Matched.Stmt :=
  _root_.PlanarDrift.Residual.Matched.proof_of Gauge.Affine.proof Gauge.Density.proof
    Gauge.Residual.proof Gauge.Divergence.proof Gauge.Current.proof CG.Affine.proof TK.Ratio.proof
    TK.Interior.proof

theorem Residual.QuotientEquation.proof : Residual.QuotientEquation.Stmt :=
  _root_.PlanarDrift.Residual.QuotientEquation.proof_of Gauge.Affine.proof Gauge.Density.proof
    Gauge.Residual.proof Gauge.Divergence.proof Gauge.Current.proof TK.Ratio.proof

theorem Residual.QuotientField.proof : Residual.QuotientField.Stmt :=
  _root_.PlanarDrift.Residual.QuotientField.proof_of Gauge.Affine.proof Gauge.Density.proof
    Gauge.Residual.proof Gauge.Divergence.proof Gauge.Current.proof Residual.Matched.proof

theorem Residual.QuotientProducts.proof : Residual.QuotientProducts.Stmt :=
  _root_.PlanarDrift.Residual.QuotientProducts.proof_of Gauge.Affine.proof Gauge.Density.proof
    Gauge.Residual.proof Gauge.Divergence.proof Gauge.Current.proof Residual.Matched.proof

end PlanarDrift
