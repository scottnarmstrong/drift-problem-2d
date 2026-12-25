module

public import PlanarDrift.Proofs.Elliptic.GaugeNorms.Affine
public import PlanarDrift.Proofs.Flow.Units.Holder
public import PlanarDrift.Proofs.Flow.Units.Law
public import PlanarDrift.Statements.Flow.Units
public import PlanarDrift.Statements.Model.Covariance
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Model.Covariance.Running
public import PlanarDrift.Proofs.Model.SetupCovariance

/-! Target `Flow.Units.Stmt`, the change of units (§7.1, §7.2, §7.4), from the
behaviour of the resolvents, the gauge and the excess under similarities. The periodicity of the
covariances of `𝖯_r b` is a clause of `Covariance.Pointwise.Stmt`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace FlowUnits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem holderNorm_units (α : ℝ) (z : Plane) {s : ℝ} (hs : 0 < s) (e : Plane → E) :
    holderNorm α z 1 (fun y => s • e (s • y)) = ENNReal.ofReal s * holderNorm α (s • z) s e := by
  rw [holderNorm_smul α z 1 hs.le fun y => e (s • y), Norms.holderNorm_eq one_pos,
    Norms.holderNorm_eq hs]
  simp only [one_smul, smul_add]

/-- A square of side `s` is good at the length `s` if and only if the unit square is a good cell in
units of `s`, §7.1. -/
theorem isGood_iff (hG : Gauge.Affine.Stmt) (hC : CG.Affine.Stmt) {s η : ℝ} (hs : 0 < s)
    (hη : 0 ≤ η) (σ δ : ℝ) (b : Drift) (z : Plane) :
    IsGood (density η b s) (stream η b s) (residual η b s) σ s δ (s • z) s ↔
      IsGoodCell (s * η) (Drift.dilate s b) σ δ z := by
  have h := hG η s s 1 b _ (LinearIsometryEquiv.refl ℝ Plane) 0 hη hs hs b.measurable_coe
    b.norm_value_le rfl fun p => (one_smul ℝ _).symm
  rw [similar_eq, div_self hs.ne', density_congr (Drift.dilate_ae_eq b s).symm,
    residual_congr (Drift.dilate_ae_eq b s).symm, stream_congr (Drift.dilate_ae_eq b s).symm] at h
  have h1 : density (s * η) (Drift.dilate s b) 1 = rescale 0 s (density η b s) :=
    funext fun y => (h y).1
  have h2 : residual (s * η) (Drift.dilate s b) 1 = fun y => s • residual η b s (s • y) :=
    funext fun y => by
      have h4 := (h y).2.1
      rw [zero_add] at h4
      exact h4
  have h3 : stream (s * η) (Drift.dilate s b) 1 = rescale 0 s (stream η b s) :=
    funext fun y => (h y).2.2.trans (one_mul _)
  have hz (k : Fin 2 → ℤ) :
      s • z + s • latticePoint k = 0 + s • (z + (1 : ℝ) • latticePoint k) := by
    simp
  have he (k : Fin 2 → ℤ) : excess (z + (1 : ℝ) • latticePoint k) 1 (rescale 0 s (density η b s))
      (rescale 0 s (stream η b s)) σ =
      excess (s • z + s • latticePoint k) s (density η b s) (stream η b s) σ := by
    rw [(hC 0 _ s 1 σ _ _ hs one_pos).2.2, hz, mul_one]
  have hm (c x : Plane) : 0 + s • x ∈ openSquare (0 + s • c) s ↔ x ∈ openSquare c 1 := by
    have := Norms.mem_openSquare_aff (z := 0) (c := c) (t := 1) hs x
    rwa [mul_one] at this
  have hn (k : Fin 2 → ℤ) :
      (openSquare (s • z + s • latticePoint k) s ∩ openSquare (s • z) s).Nonempty ↔
        (openSquare (z + (1 : ℝ) • latticePoint k) 1 ∩ openSquare z 1).Nonempty := by
    rw [hz, ← zero_add (s • z)]
    constructor
    · rintro ⟨x, hx⟩
      have hx' : 0 + s • (s⁻¹ • x) = x := by rw [smul_inv_smul₀ hs.ne', zero_add]
      rw [← hx'] at hx
      exact ⟨s⁻¹ • x, (hm _ _).1 hx.1, (hm _ _).1 hx.2⟩
    · rintro ⟨x, hx⟩
      exact ⟨0 + s • x, (hm _ _).2 hx.1, (hm _ _).2 hx.2⟩
  have hr : ENNReal.ofReal 1 * holderNorm (1 / 8) z 1 (fun y => s • residual η b s (s • y)) =
      ENNReal.ofReal s * holderNorm (1 / 8) (s • z) s (residual η b s) := by
    rw [ENNReal.ofReal_one, one_mul, holderNorm_units _ z hs]
  rw [IsGoodCell, h1, h2, h3]
  constructor
  · intro hg
    refine ⟨hr.trans_le hg.residual, fun k hk => ?_⟩
    rw [he]
    exact hg.excess k ((hn k).2 hk)
  · intro hg
    refine ⟨hr.symm.trans_le hg.residual, fun k hk => ?_⟩
    rw [← he]
    exact hg.excess k ((hn k).1 hk)

/-- The probabilities of leaving a set, in units of `s`. -/
theorem exitProb_dilate (hK : Killed.Affine.Stmt) {s K : ℝ} (hs : 0 < s) (hK0 : 0 < K) (η : ℝ)
    (b : Drift) {U : Set Plane} (hU : IsOpen U) (y : Plane) :
    exitProb ((fun x => s • x) ⁻¹' U) (s * η) (Drift.dilate s b) K y =
      exitProb U η b (K * s) (s • y) := by
  have h := (hK U η 1 s b _ (LinearIsometryEquiv.refl ℝ Plane) 0 hU (.inl one_pos) hs
    b.measurable_coe b.norm_value_le rfl).2.2 (K * s) (by positivity) y
  rw [similar_eq, killedLaw_congr (Drift.dilate_ae_eq b s).symm,
    mul_div_cancel_right₀ _ hs.ne'] at h
  simp only [LinearIsometryEquiv.coe_refl, id_eq, zero_add] at h
  rw [exitProb, exitProb, h, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_const_smul s) .univ, preimage_univ]

end FlowUnits

open FlowUnits in
/-- **The change of units**, §7.1, §7.2, §7.4. -/
theorem Flow.Units.proof_of (hK : Killed.Affine.Stmt) (hP : Covariance.Pointwise.Stmt)
    (hM : Model.Measurable.Stmt.{0}) : Flow.Units.Stmt := by
  have hA := Resolvent.Affine.proof
  intro μ _ Q hμ s hs
  have hs0 : 0 < s := one_pos.trans_le hs
  have hm : Measurable (Drift.dilate s) := (Drift.continuous_dilate hs0.ne').measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 ‹_›, finiteRange_dilate hμ hs,
    fun η σ δ b z hη => isGood_iff Gauge.Affine.proof CG.Affine.proof hs0 hη σ δ b z,
    fun η K b U y _ hK0 hU => exitProb_dilate hK hs0 hK0 η b hU y, ?_⟩
  rintro n rfl
  have hn : 0 < n := by exact_mod_cast hs0
  refine ⟨isDriftLaw_dilate hμ hn, fun η K hη hK0 => ⟨?_, ?_⟩⟩
  · have hr : 0 < K * n := by positivity
    have h1 : ENNReal.ofReal ((n : ℝ) ^ 2) * ∫⁻ b : Drift, (∫⁻ x in unitCell,
        secondMom (n * η) b K x) ∂(μ.map (Drift.dilate n)) =
        ∫⁻ b : Drift, (∫⁻ x in unitCell, secondMom η b (K * n) x) ∂μ := by
      rw [lintegral_dilate μ hs0.ne', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp only [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top (r := (n : ℝ) ^ 2)),
        ← secondMom_dilate hA η _ hK0 hs0]
      have hmeas : Measurable fun q : Drift × Plane =>
          secondMom η q.1 (K * n) ((n : ℝ) • q.2) := by
        have h := (measurable_secondMom (η := η) hM hr).comp
          ((measurable_fst (α := Drift) (β := Plane)).prodMk (measurable_snd.const_smul (n : ℝ)))
        simp only [Function.comp_def] at h
        exact h
      rw [lintegral_secondMom_swap hM hr, lintegral_lintegral_swap hmeas.aemeasurable]
      exact setLIntegral_smul (g := fun x => ∫⁻ b : Drift, secondMom η b (K * n) x ∂μ)
        (lintegral_secondMom_periodic hA hμ hr) hn
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
    simp only [secondMom] at h2
    rw [runningDiffusivity, runningDiffusivity, ← h2]
    field_simp
  · obtain ⟨C, c, -, h⟩ := hP (η * (K * n))
    have h1 := integral_cov_smul (μ := μ) (F := fun b => resolventMean η b (K * n) b) (i := 0)
      (j := 0) (fun k y y' => ((h μ Q η (K * n) hμ hη (by positivity) le_rfl 0 0 y y').2.2 k).2) hn
    have h2 : runningStrength (μ.map (Drift.dilate n)) (n * η) K =
        runningStrength μ η (K * n) / (n : ℝ) ^ 2 := by
      rw [runningStrength, runningStrength, ← h1, covIntegral]
      simp only [cov_dilate μ hs0.ne', mean_dilate hA η _ hK0 hs0]
    rw [h2]
    field_simp

end PlanarDrift
