module

public import PlanarDrift.Statements.Residual.Leading
public import PlanarDrift.Statements.Model.Continuity
public import PlanarDrift.Proofs.Residual.LeadingA.Operator
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import PlanarDrift.Proofs.Residual.Tests.Completion

/-! `Residual.LocalField`, §11.4: the local residual `ê_z` is jointly measurable and bounded by
`δ`, and its integrals against `𝓑ψ` are the conditional expectations of those of `ẽ`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace LeadingLocal

variable {S : Scales}

lemma measurableSet_haloAt (S : Scales) (z : Fin 2 → ℤ) : MeasurableSet (S.haloAt z) :=
  (Norms.isOpen_openSquare _ _).measurableSet

lemma trueField_apply (S : Scales) (b : Plane → Plane) (y : Plane) :
    S.trueField b y = S.r₀ • residual S.η b S.r₀ (S.r₀ • y) := by
  simp only [Scales.trueField, rescale, Pi.smul_apply, zero_add]

/-- A continuous function on a product, with the second variable in other units. -/
private lemma continuous_units {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : X → Plane → E} (h : Continuous fun q : X × Plane => f q.1 q.2) (r : ℝ) :
    Continuous fun q : X × Plane => r • f q.1 (r • q.2) := by
  have h2 : Continuous fun q : X × Plane => (q.1, r • q.2) := by fun_prop
  exact (h.comp h2).const_smul r

lemma continuous_trueField₂ (hC : Model.Continuous.Stmt) (hη : 0 < S.η) (hr : 0 < S.r₀) :
    Continuous fun q : Drift × Plane => S.trueField q.1 q.2 := by
  have h := continuous_units (f := fun (b : Drift) y => residual S.η b S.r₀ y)
    (hC S.η S.r₀ hη.le hr).2.1 S.r₀
  simp only [trueField_apply]
  exact h

lemma measurable_trueField (hC : Model.Continuous.Stmt) (hη : 0 < S.η) (hr : 0 < S.r₀) :
    Measurable fun q : Drift × Plane => S.trueField q.1 q.2 :=
  (continuous_trueField₂ hC hη hr).measurable

lemma continuous_trueField (hC : Model.Continuous.Stmt) (hη : 0 < S.η) (hr : 0 < S.r₀)
    (b : Drift) : Continuous (S.trueField b) := by
  exact (continuous_trueField₂ hC hη hr).uncurry_left (f := fun (b : Drift) => S.trueField b) b

/-- `|ẽ| ≤ δ` in `z + (-2,2)²` if `𝒢(□_z)` holds. -/
lemma norm_trueField_le (hr : 0 < S.r₀) (hN : 4 ≤ S.N) (hδ : 0 ≤ S.δ) {z : Fin 2 → ℤ} {b : Drift}
    (hb : b ∈ S.good z) {y : Plane} (hy : y ∈ openSquare (latticePoint z) 4) :
    ‖S.trueField b y‖ ≤ S.δ := by
  have hN' : (4 : ℝ) ≤ S.N := by exact_mod_cast hN
  have h1 : S.r₀ • y ∈ openSquare (S.r₀ • latticePoint z) (S.N * S.r₀) := fun i => by
    have := hy i
    have e : (S.r₀ • y) i - (S.r₀ • latticePoint z) i = S.r₀ * (y i - latticePoint z i) := by
      simp; ring
    rw [e, abs_mul, abs_of_pos hr]
    nlinarith
  have h2 := hb.residual
  have h3 : ‖residual S.η b S.r₀ (S.r₀ • y)‖ₑ ≤
      holderNorm (99 / 100) (S.r₀ • latticePoint z) (S.N * S.r₀) (residual S.η b S.r₀) :=
    (le_iSup₂ (f := fun x (_ : x ∈ openSquare (S.r₀ • latticePoint z) (S.N * S.r₀)) =>
      ‖residual S.η b S.r₀ x‖ₑ) _ h1).trans le_self_add
  have h4 := (mul_le_mul_right h3 (ENNReal.ofReal (S.N * S.r₀))).trans h2
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hδ] at h4
  simp only [Scales.trueField, rescale, Pi.smul_apply, zero_add, norm_smul,
    Real.norm_of_nonneg hr.le]
  refine le_trans ?_ h4
  gcongr
  nlinarith

lemma measurable_trueInt (hC : Model.Continuous.Stmt) (hη : 0 < S.η) (hr : 0 < S.r₀)
    {ψ : Plane → Plane} (hψ : ContDiff ℝ 2 ψ) : Measurable (S.trueInt ψ) := by
  have h : Measurable fun q : Drift × Plane => ⟪S.trueField q.1 q.2, resolventOp S.σ ψ q.2⟫ :=
    Measurable.inner (measurable_trueField hC hη hr)
      ((continuous_op hψ S.σ).measurable.comp measurable_snd)
  exact (StronglyMeasurable.integral_prod_right (ν := volume) h.stronglyMeasurable).measurable

/-- The integrals of `ê_z` are averages of those of `ẽ`: Fubini's theorem on `𝒢(□_z)`. -/
lemma localInt_eq (hC : Model.Continuous.Stmt) (hη : 0 < S.η) (hr : 0 < S.r₀) (hN : 4 ≤ S.N)
    (hδ : 0 ≤ S.δ) {z : Fin 2 → ℤ} (hG : MeasurableSet (S.good z))
    {ψ : Plane → Plane} {B : ℝ} (hψ : IsCkTest 2 1 (openSquare (latticePoint z) 4) B ψ)
    (b : Drift) :
    S.localInt z ψ b = Drift.localMean S.μ (S.haloAt z) (S.good z) (S.trueInt ψ) b := by
  obtain ⟨K, hK0, hK⟩ := exists_op_test_le |S.σ - 1|
  obtain ⟨hB, h1, h2⟩ := hK S.σ le_rfl _ B ψ hψ
  set V := openSquare (latticePoint z) 4
  set w := resolventOp S.σ ψ
  set κ := (Drift.condLaw S.μ (S.haloAt z) (Drift.cut (S.haloAt z) b)).restrict (S.good z)
    with hκ
  have : IsFiniteMeasure κ := by rw [hκ]; infer_instance
  have hV : MeasurableSet V := (Norms.isOpen_openSquare _ _).measurableSet
  have hF := measurable_trueField hC hη hr
  have hw : Measurable w := (continuous_op hψ.contDiff S.σ).measurable
  have hbd : ∀ᵐ d : Drift ∂κ, ∀ y ∈ V, ‖S.trueField d y‖ ≤ S.δ :=
    (ae_restrict_mem hG).mono fun d hd y hy => norm_trueField_le hr hN hδ hd hy
  have hm : Measurable fun q : Drift × Plane => ⟪S.trueField q.1 q.2, w q.2⟫ :=
    Measurable.inner hF (hw.comp measurable_snd)
  have hint : Integrable (fun q : Drift × Plane => ⟪S.trueField q.1 q.2, w q.2⟫)
      (κ.prod (volume.restrict V)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (S.δ * (K * B)) ?_
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).2 ?_
    filter_upwards [hbd] with d hd
    filter_upwards [ae_restrict_mem hV] with y hy
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hd y hy) (h1 y) (norm_nonneg _) hδ)
  have e1 : ∀ f : Plane → Plane, ∫ y, ⟪f y, w y⟫ = ∫ y in V, ⟪f y, w y⟫ := fun f =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [h2 y hy, inner_zero_right]).symm
  have e2 : S.localInt z ψ b = ∫ y in V, ∫ d : Drift, ⟪S.trueField d y, w y⟫ ∂κ := by
    refine (e1 _).trans (setIntegral_congr_fun hV fun y hy => ?_)
    have hi : Integrable (fun d : Drift => S.trueField d y) κ :=
      Integrable.of_bound (hF.comp measurable_prodMk_right).aestronglyMeasurable S.δ
        (hbd.mono fun d hd => hd y hy)
    have := (innerSL ℝ (w y)).integral_comp_comm hi
    simp only [innerSL_apply_apply] at this
    simp only [real_inner_comm (w y)]
    exact this.symm
  rw [e2, integral_integral_swap (f := fun y (d : Drift) => ⟪S.trueField d y, w y⟫) hint.swap]
  exact integral_congr_ae (.of_forall fun d => (e1 _).symm)

/-- `|∫ ẽ·𝓑ψ| ≤ C δ B` on `𝒢(□_z)`. -/
lemma exists_abs_trueInt_le (hC : Model.Continuous.Stmt) (s : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (S : Scales)
    (z : Fin 2 → ℤ), 0 < S.η → 0 < S.r₀ → 4 ≤ S.N → 0 ≤ S.δ → |S.σ - 1| ≤ s →
    ∀ (ψ : Plane → Plane) (B : ℝ), IsCkTest 2 1 (openSquare (latticePoint z) 4) B ψ →
      ∀ b ∈ S.good z, |S.trueInt ψ b| ≤ C * S.δ * B := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_op_le s
  refine ⟨16 * K, by positivity, fun S z hη hr hN hδ hσ ψ B hψ b hb => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (by simpa using hψ.bound 0 (by norm_num) 0)
  have hV := (Norms.isOpen_openSquare (latticePoint z) 4).measurableSet
  have hvol : volume.real (openSquare (latticePoint z) 4) = 16 := by
    rw [measureReal_def, Norms.volume_openSquare _ (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hbd : ∀ᵐ y ∂volume.restrict (openSquare (latticePoint z) 4),
      ‖S.trueField b y‖ ≤ S.δ := (ae_restrict_mem hV).mono fun y hy =>
    norm_trueField_le hr hN hδ hb hy
  have hc := continuous_trueField hC hη hr b
  have hi : IntegrableOn (S.trueField b) (openSquare (latticePoint z) 4) :=
    Integrable.of_bound hc.aestronglyMeasurable _ hbd
  have h1 := hK S.σ hσ _ B ψ hψ _ hi
  have h2 : ∫ y in openSquare (latticePoint z) 4, ‖S.trueField b y‖ ≤ 16 * S.δ := by
    refine (integral_mono_ae hi.norm (integrable_const S.δ) hbd).trans (le_of_eq ?_)
    rw [setIntegral_const, hvol, smul_eq_mul]
  calc _ ≤ K * B * (16 * S.δ) := h1.trans (by gcongr)
    _ = _ := by ring

end LeadingLocal

open LeadingLocal

theorem Residual.LocalField.proof_of (hC : Model.Continuous.Stmt)
    (hG : Residual.GoodMeasurable.Stmt) (hL : Residual.LocalMean.Stmt) :
    Residual.LocalField.Stmt := by
  obtain ⟨C, hC0, hCb⟩ := exists_abs_trueInt_le hC 1
  refine ⟨C, hC0, fun S z hη hr hN hδ hσ' => ?_⟩
  have hσ : |S.σ - 1| ≤ 1 := abs_le.2 ⟨by linarith [hσ'.1], by linarith [hσ'.2]⟩
  have hGm : MeasurableSet (S.good z) := (hG S.μ S.Q S.η S.P S.δ S.r₀ S.N _ hη hr).1
  have hU := measurableSet_haloAt S z
  obtain ⟨-, hm, hb, -, -⟩ := hL Plane S.μ (S.haloAt z) (S.good z) hU hGm
  obtain ⟨hs, -, hb', -, -⟩ := hL ℝ S.μ (S.haloAt z) (S.good z) hU hGm
  refine ⟨hm Plane (fun d y => S.trueField d y) (measurable_trueField hC hη hr),
    fun b y hy => hb _ S.δ hδ (fun d hd => norm_trueField_le hr hN hδ hd hy) b,
    fun ψ B hψ => ?_⟩
  have e := localInt_eq hC hη hr hN hδ hGm hψ
  have hB : 0 ≤ B := (norm_nonneg _).trans (by simpa using hψ.bound 0 (by norm_num) 0)
  refine ⟨?_, e, fun b => ?_⟩
  · rw [funext e]
    exact hs _ (measurable_trueInt hC hη hr hψ.contDiff)
  · rw [e]
    exact hb' _ _ (by positivity) (hCb S z hη hr hN hδ hσ ψ B hψ) b

end PlanarDrift
