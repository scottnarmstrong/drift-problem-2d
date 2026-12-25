module

public import PlanarDrift.Proofs.Model.SetupSpace
public import PlanarDrift.Statements.Elliptic.Gauge
public import PlanarDrift.Statements.Excess.Transfer
public import PlanarDrift.Statements.Model.Gauge

/-! `Excess.LocalGauge`: the gauges of a drift are local gauges in every square; Lemma 3.1 (ii) and
(3.4), §3.1, with the bounds of the gauge for one drift. -/

public section

open MeasureTheory Set

namespace PlanarDrift

/-- The gauges of a drift are local gauges, from the four statements on the gauge. -/
theorem Excess.LocalGauge.proof_of (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt)
    (hV : Gauge.Divergence.Stmt) (hJ : Gauge.Current.Stmt) : Excess.LocalGauge.Stmt := by
  intro η r b hη hr z l hl
  have hm := b.measurable_coe
  have hb := b.norm_value_le
  obtain ⟨C₁, h1, H₁⟩ := hD (η * r)
  obtain ⟨C₂, H₂⟩ := hR (η * r)
  obtain ⟨c1, b1, -⟩ := H₁ η r b hη.le hr le_rfl hm hb
  obtain ⟨-, -, c2, b2, -⟩ := H₂ η r b hη.le hr le_rfl hm hb
  obtain ⟨d1, d2⟩ := hV η r b hη.le hr hm hb
  obtain ⟨p, q, hpq, hc⟩ := hJ η r b hη.le hr hm hb
  have hC : 0 ≤ |C₂| * (η * r) := by positivity
  refine ⟨⟨c1.aestronglyMeasurable, c2.aestronglyMeasurable, C₁ + |C₂| * (η * r), by linarith,
    .of_forall fun x => ⟨?_, ?_, ?_⟩⟩, d1.contDiffOn, fun x _ => d2 x, fun x _ => rfl,
    p, q, (hpq z l hl).1, (hpq z l hl).2, ae_restrict_of_ae (hc.mono fun x hx => ?_)⟩
  · exact (inv_anti₀ (by linarith) (by linarith)).trans (b1 x).1
  · linarith [(b1 x).2]
  · have : C₂ * (η * r) ≤ |C₂| * (η * r) := by gcongr; exact le_abs_self _
    linarith [b2 x]
  · rw [← hx, smul_smul, mul_comm]

end PlanarDrift
