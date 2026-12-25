module

public import PlanarDrift.Proofs.Residual.Comparison.Identity
public import PlanarDrift.Statements.Elliptic.Equations

/-! Target `Residual.QuotientEquation`: the equation of `χ - 1` in units of `s`, §11.3, from
(6.4) with `λ = 1` for the gauge of `d` at the length `s`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Comparison

open Spaces

/-- The statements on the gauge of a drift which this folder uses. -/
structure Gauges : Prop where
  aff : Gauge.Affine.Stmt
  dens : Gauge.Density.Stmt
  resid : Gauge.Residual.Stmt
  diver : Gauge.Divergence.Stmt
  curr : Gauge.Current.Stmt

lemma Gauges.unit (H : Gauges) {η r S : ℝ} (hη : 0 < η) (hr : 0 < r) (hS : 0 < S) (b : Drift)
    (z : Plane) : UnitGauge (r / S) (S * η) (rescale z S b) (rescale z S (density η b r))
      (rescale z S (stream η b r)) (rescale z S (S • residual η b r)) :=
  unitGauge H.aff H.dens H.resid H.diver H.curr hη hr hS b.measurable_coe
    b.norm_value_le z

/-- The gauge at the length `s` in units of `s`. -/
lemma Gauges.unit_self (H : Gauges) {η s : ℝ} (hη : 0 < η) (hs : 0 < s) (b : Drift)
    (z : Plane) : UnitGauge 1 (s * η) (rescale z s b) (rescale z s (density η b s))
      (rescale z s (stream η b s)) (rescale z s (s • residual η b s)) := by
  have := H.unit hη hs hs b z
  rwa [div_self hs.ne'] at this

variable {r η : ℝ} {b : Plane → Plane} {ρ k : Plane → ℝ} {e : Plane → Plane} {V : Set Plane}

lemma UnitGauge.isCoeff (G : UnitGauge r η b ρ k e) (V : Set Plane) : IsCoeff V ρ k := by
  obtain ⟨M, hM, h⟩ := G.bounds
  exact ⟨G.cont_rho.aestronglyMeasurable, G.cont_k.aestronglyMeasurable, M, hM, .of_forall h⟩

lemma UnitGauge.isLocalGauge (G : UnitGauge r η b ρ k e) (hV : IsOpen V)
    (hb : Bornology.IsBounded V) : IsLocalGauge V r (fun y => η • b y) ρ k e := by
  obtain ⟨Dρ, Dk, h1, h2⟩ := G.current
  obtain ⟨R, hR, hVR⟩ := exists_subset_openSquare hb
  obtain ⟨h3, h4⟩ := h1 0 R hR
  refine ⟨G.isCoeff V, G.contDiff.contDiffOn, fun x _ => G.div_eq x, fun x _ => G.curl_eq x,
    Dρ, Dk, Bg.H1Restrict.proof _ V hV hVR _ _ h3, Bg.H1Restrict.proof _ V hV hVR _ _ h4, ?_⟩
  filter_upwards [ae_restrict_of_ae h2] with x hx
  rw [← hx, smul_smul, mul_comm η]

lemma isH1Loc_of_isH1 {u : Plane → ℝ} {p : Plane → Plane} (h : IsH1 V u p) : IsH1Loc V u p :=
  fun z l hz => Bg.H1Restrict.proof V _ (isOpen_openSquare z l) (subset_closure.trans hz) u p h

theorem _root_.PlanarDrift.Residual.QuotientEquation.proof_of (hA : Gauge.Affine.Stmt)
    (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) (hV : Gauge.Divergence.Stmt)
    (hC : Gauge.Current.Stmt) (hT : TK.Ratio.Stmt) : Residual.QuotientEquation.Stmt := by
  intro η r s b d X U V p hη hs hsr hU hbd hVo hVb hVU hp
  have hr : 0 < r := hs.trans_le hsr
  have G' := Gauges.unit_self ⟨hA, hD, hR, hV, hC⟩ hη hs d X
  obtain ⟨pw, hw1, hw2⟩ := adjoint_rescale hA hD hη hr hs b.measurable_coe b.norm_value_le X
  have hag := ae_agree hU hbd X hs
  have key := hT V (s * η) 1 ((s / r) ^ 2) 1 (rescale X s d) _ _ _ hVo one_pos
    (measurable_rescale d.measurable_coe X s) (fun x => d.norm_value_le _)
    (G'.isLocalGauge hVo hVb) (rescale X s (density η b r)) (densityQuotient η b d r s X) pw p
    (fun z l _ => hw1 z l (subset_univ _)) (isH1Loc_of_isH1 hp)
    (.of_forall fun x => by
      have h := (G'.rho_pos x).ne'
      simp only [densityQuotient, rescale] at h ⊢
      field_simp) fun φ hφ => ?_
  · simp only [one_pow, one_mul, mul_one] at key
    exact key
  · have h := hw2 φ (hφ.mono (subset_univ V))
    rw [Measure.restrict_univ] at h
    have off : ∀ x ∉ V, φ x = 0 ∧ ∇ φ x = 0 := fun x hx =>
      ⟨hφ.eq_zero_of_notMem hx, hφ.gradient_eq_zero_of_notMem hx⟩
    rw [integral_eq_restrict (V := V) fun x hx => by simp [(off x hx).1, (off x hx).2],
      integral_eq_restrict (V := V) fun x hx => by simp [(off x hx).1]] at h
    simp only [mul_one]
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hag, ae_restrict_mem hVo.measurableSet] with x h1 h2
    rw [h1 (hVU x h2)]

end PlanarDrift.Comparison
