module

public import PlanarDrift.Proofs.Residual.Comparison.Unit
public import PlanarDrift.Proofs.Model.SetupSpace
public import PlanarDrift.Statements.Residual.Comparison

/-! Targets `Residual.Flux` and `Residual.Identity`: Lemma 11.1, (11.1) and
(11.2), §11.1. All computations are done in units of `S`, where the gauges are
`UnitGauge`s. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Comparison

open Spaces

/-! ### The quotient of two densities -/

lemma isH1_of_nonpos {z : Plane} {l : ℝ} (hl : l ≤ 0) (u : Plane → ℝ) (p : Plane → Plane) :
    IsH1 (openSquare z l) u p := by
  have h : openSquare z l = ∅ := eq_empty_of_forall_notMem fun x hx => by
    have := (abs_nonneg _).trans_lt (hx 0)
    linarith
  rw [h]
  refine ⟨?_, ?_, fun φ _ i => ?_⟩ <;> simp

variable {r s η : ℝ} {b d : Plane → Plane} {ρ k ρ' k' : Plane → ℝ} {e e' : Plane → Plane}

/-- `χ = ρ/ρ'` is in `H¹` of every square. -/
lemma UnitGauge.exists_quotient (G : UnitGauge r η b ρ k e) (G' : UnitGauge s η d ρ' k' e') :
    ∃ p, ∀ (z : Plane) (l : ℝ), IsH1 (openSquare z l) (fun y => ρ y / ρ' y) p := by
  obtain ⟨Dρ, _, h1, -⟩ := G.current
  obtain ⟨Dρ', _, h2, -⟩ := G'.current
  obtain ⟨M, hM, h3⟩ := G.bounds
  obtain ⟨M', hM', h4⟩ := G'.bounds
  refine ⟨fun x => (ρ' x)⁻¹ • Dρ x - (ρ x / ρ' x ^ 2) • Dρ' x, fun z l => ?_⟩
  rcases le_or_gt l 0 with hl | hl
  · exact isH1_of_nonpos hl _ _
  have g1 := (h1 z l hl).1
  have g2 := (h2 z l hl).1
  refine (h1Div _ (isOpen_openSquare z l) ρ ρ' Dρ Dρ' M'⁻¹ (inv_pos.2 hM') g2
    (.of_forall fun x => (h4 x).1) ?_).1 g1
  refine g2.gradMemLp.of_le_mul (c := M) (G.cont_rho.aestronglyMeasurable.smul
    g2.gradMemLp.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_of_nonneg ((inv_pos.2 hM).le.trans (h3 x).1)]
  exact mul_le_mul_of_nonneg_right (h3 x).2.1 (norm_nonneg _)

lemma UnitGauge.rho_pos (G : UnitGauge r η b ρ k e) (y : Plane) : 0 < ρ y := by
  obtain ⟨M, hM, h⟩ := G.bounds
  exact (inv_pos.2 hM).trans_le (h y).1

lemma UnitGauge.cont_quotient (G : UnitGauge r η b ρ k e) (G' : UnitGauge s η d ρ' k' e') :
    Continuous fun y => ρ y / ρ' y :=
  G.cont_rho.div G'.cont_rho fun y => (G'.rho_pos y).ne'

/-- The product of two continuous functions in `H¹` of a bounded open set. -/
lemma isH1_mul {V : Set Plane} (hV : IsOpen V) (hb : Bornology.IsBounded V) {u v : Plane → ℝ}
    {p q : Plane → Plane} (hu : IsH1 V u p) (hv : IsH1 V v q) (cu : Continuous u)
    (cv : Continuous v) : IsH1 V (fun x => u x * v x) (fun x => u x • q x + v x • p x) := by
  obtain ⟨M, hM⟩ := exists_bound hb cu
  obtain ⟨M', hM'⟩ := exists_bound hb cv
  refine (h1Mul V hV u v p q hu hv).2 (memLp_of_continuous hV hb (cu.mul cv) 2)
    (MemLp.add ?_ ?_)
  · refine hv.gradMemLp.of_le_mul (c := M) (cu.aestronglyMeasurable.smul
      hv.gradMemLp.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
  · refine hu.gradMemLp.of_le_mul (c := M') (cv.aestronglyMeasurable.smul
      hu.gradMemLp.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM' x hx) (norm_nonneg _)

/-- (11.2) for two gauges in the same units. -/
theorem UnitGauge.identity (G : UnitGauge r η b ρ k e) (G' : UnitGauge s η d ρ' k' e')
    {p φ : Plane → Plane}
    (hp : ∀ (z : Plane) (l : ℝ), IsH1 (openSquare z l) (fun y => ρ y / ρ' y) p) (σ : ℝ)
    (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hbd : ∀ᵐ y, y ∈ tsupport φ → b y = d y) :
    (∫ y, (⟪(η * ρ y) • b y, φ y⟫ + (σ - 1) * ρ y * divergence φ y)) -
        ∫ y, (⟪(η * ρ' y) • d y, φ y⟫ + (σ - 1) * ρ' y * divergence φ y) =
      identityPair ρ' k' e' σ (fun y => ρ y / ρ' y) p φ := by
  obtain ⟨R, hR, hs⟩ := exists_square hc
  have hV := isOpen_openSquare 0 R
  have hb := isBounded_openSquare 0 R
  have := finite_of_bounded hb
  obtain ⟨Dρ, Dk, hH, hcur⟩ := G'.current
  obtain ⟨h1, h2⟩ := hH 0 R hR
  have cχ := G.cont_quotient G'
  have cw : Continuous fun y => ρ y / ρ' y - 1 := cχ.sub continuous_const
  have hw : IsH1 (openSquare 0 R) (fun y => ρ y / ρ' y - 1) p :=
    ((hp 0 R).sub (IsH1.const (1 : ℝ))).congr_ae (.of_forall fun x => by simp)
      (.of_forall fun x => by simp)
  have off : ∀ x ∉ openSquare 0 R, x ∉ tsupport φ := fun x hx h => hx (hs h)
  have mφ := memLp_of_continuous hV hb h.continuous 2
  have md := memLp_of_continuous hV hb (continuous_divergence h) 2
  have mb : ∀ {β : Plane → Plane} {f : Plane → ℝ}, Measurable β → (∀ x, ‖β x‖ ≤ 1) →
      Continuous f → Integrable (fun y => ⟪(η * f y) • β y, φ y⟫ + (σ - 1) * f y * divergence φ y)
        (volume.restrict (openSquare 0 R)) := fun {β f} hβ hβ1 hf => by
    have m1 : MemLp (fun y => (η * f y) • β y) 2 (volume.restrict (openSquare 0 R)) := by
      refine (memLp_of_continuous hV hb (hf.const_mul η) 2 (f := fun y => η * f y)).of_le_mul
        (c := 1) ((hf.const_mul η).aestronglyMeasurable.smul hβ.aestronglyMeasurable)
        (.of_forall fun x => ?_)
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hβ1 x) (norm_nonneg _)
    exact (integrable_inner m1 mφ).add (integrable_mul (memLp_of_continuous hV hb
      (hf.const_mul (σ - 1)) 2 (f := fun y => (σ - 1) * f y)) md)
  have j1 := mb G.measurable G.norm_le G.cont_rho
  have j2 := mb G'.measurable G'.norm_le G'.cont_rho
  have j3 : Integrable (fun y => ⟪(η * ρ y) • b y, φ y⟫ + (σ - 1) * ρ y * divergence φ y -
      (⟪(η * ρ' y) • d y, φ y⟫ + (σ - 1) * ρ' y * divergence φ y))
      (volume.restrict (openSquare 0 R)) := j1.sub j2
  rw [identityPair,
    integral_eq_restrict (V := openSquare 0 R) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (off x hx), div_zero_off (off x hx)]; simp,
    integral_eq_restrict (V := openSquare 0 R) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (off x hx), div_zero_off (off x hx)]; simp,
    integral_eq_restrict (V := openSquare 0 R) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (off x hx), div_zero_off (off x hx),
        curl_zero_off (off x hx)]; simp,
    ← integral_sub j1 j2, ← integral_add_zeros j3
    (integral_div_zero hV hb (isH1_mul hV hb hw h1 cw G'.cont_rho) h hc hs)
    (integral_curl_zero hV hb (isH1_mul hV hb hw h2 cw G'.cont_k) h hc hs)
    (integral_div_zero hV hb hw h hc hs) 1 1 (-σ)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hcur, ae_restrict_of_ae hbd] with x hx hx'
  have hpos := (G'.rho_pos x).ne'
  have e0 : ⟪(η * ρ x) • b x, φ x⟫ = ρ x / ρ' x * ⟪e' x - Dρ x - rot (Dk x), φ x⟫ := by
    by_cases hxs : x ∈ tsupport φ
    · rw [← hx, hx' hxs, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      field_simp
    · rw [image_eq_zero_of_notMem_tsupport hxs]; simp
  have e1 : ρ x = ρ x / ρ' x * ρ' x := by field_simp
  simp only [e0, hx]
  set χ := ρ x / ρ' x
  rw [e1]
  simp only [flux, Pi.neg_apply, neg_smul, sub_neg_eq_add, inner_sub_left, inner_add_left,
    inner_smul_left, rot_add, rot_smul, conj_trivial]
  ring

/-! ### The targets -/

theorem _root_.PlanarDrift.Residual.Flux.proof_of (hA : Gauge.Affine.Stmt)
    (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) (hV : Gauge.Divergence.Stmt)
    (hC : Gauge.Current.Stmt) : Residual.Flux.Stmt := by
  intro η r σ b z φ hη hr h hc
  have hb := b.measurable_coe
  have key := fun S (hS : 0 < S) =>
    unitGauge hA hD hR hV hC hη hr hS hb b.norm_value_le z
  have h2 : ∀ S : ℝ, 0 < S → _ := fun S hS =>
    (rhsPair_eq η b r σ z S φ).trans ((key S hS).flux_form σ (h.of_le (by norm_num)) hc)
  refine ⟨?_, h2⟩
  have G := key r hr
  rw [div_self hr.ne'] at G
  rw [h2 r hr]
  exact G.operator_form σ h hc

/-- Points where two drifts agree, in other units. -/
lemma ae_agree {U : Set Plane} (hU : IsOpen U) {b d : Drift} (h : Drift.AgreeOn U b d)
    (z : Plane) {S : ℝ} (hS : 0 < S) :
    ∀ᵐ y, z + S • y ∈ U → rescale z S b y = rescale z S d y := by
  have h1 : ∀ᵐ x, x ∈ U → b x = d x := (ae_restrict_iff' hU.measurableSet).1 h
  have hq : Measure.QuasiMeasurePreserving (fun y : Plane => z + S • y) volume volume :=
    (measurePreserving_add_left volume z).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure Plane)) hS.ne')
  exact hq.ae h1

theorem _root_.PlanarDrift.Residual.Identity.proof_of (hA : Gauge.Affine.Stmt)
    (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) (hV : Gauge.Divergence.Stmt)
    (hC : Gauge.Current.Stmt) : Residual.Identity.Stmt := by
  intro η r s S b d z hη hr hs hS
  have G := unitGauge hA hD hR hV hC hη hr hS b.measurable_coe b.norm_value_le z
  have G' := unitGauge hA hD hR hV hC hη hs hS d.measurable_coe d.norm_value_le z
  obtain ⟨p, hp⟩ := G.exists_quotient G'
  refine ⟨p, fun z l _ => hp z l, fun σ U φ hU hbd h hc hs => ?_⟩
  rw [rhsPair_eq, rhsPair_eq]
  exact G.identity G' hp σ (h.of_le (by norm_num)) hc
    ((ae_agree hU hbd z hS).mono fun y hy hy' => hy (hs y hy'))

end PlanarDrift.Comparison
