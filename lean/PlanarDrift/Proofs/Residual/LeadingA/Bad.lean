module

public import PlanarDrift.Proofs.Residual.LeadingA.Field

/-! Two bounds for Lemma 11.7, §11.4: the part of `∫ ẽ·𝓑φ` on the complement of `𝒢(□_z)`, by
Hölder's inequality and the fourth moment of the residual, and the second moment of the conditional
probability of this event. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.LeadingLocal

variable {S : Scales}

private lemma rpow_quarter {x : ℝ≥0∞} : (x ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = x := by
  rw [← ENNReal.rpow_mul]; norm_num

/-- `∫_V f ≤ 16 (∫_V f⁴)^{1/4}` for a square `V` of side four. -/
private lemma lintegral_square_le (c : Plane) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in openSquare c 4, f y ≤
      16 * (∫⁻ y in openSquare c 4, f y ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
  have hpq : (4 : ℝ).HolderConjugate (4 / 3) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (openSquare c 4)) hpq
    hf.aemeasurable (g := 1) aemeasurable_const
  simp only [Pi.mul_apply, Pi.one_apply, mul_one, ENNReal.one_rpow, lintegral_one,
    Measure.restrict_apply_univ, Norms.volume_openSquare c (by norm_num : (0 : ℝ) ≤ 4)] at h
  refine h.trans ?_
  rw [mul_comm]
  gcongr
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (y := _) (z := 1)
    (by norm_num) (by norm_num))).trans (le_of_eq ?_)
  norm_num

lemma measurable_fourth (hC : Model.Continuous.Stmt) (hη : 0 < S.η) (hr : 0 < S.r₀) :
    Measurable fun q : Drift × Plane => ‖S.trueField q.1 q.2‖ₑ ^ (4 : ℝ) :=
  (measurable_trueField hC hη hr).enorm.pow_const _

/-- The norm of `∫ ẽ·𝓑φ` in `L⁴(μ)`, by the fourth moment of the residual. -/
lemma exists_eLpNorm_trueInt_le (hC : Model.Continuous.Stmt) : ∃ K : ℝ, 0 < K ∧ ∀ (S : Scales)
    (z : Fin 2 → ℤ), 0 < S.η → 0 < S.r₀ → S.σ ∈ Icc (1 / 2 : ℝ) 2 →
    ∀ m : ℝ≥0∞, (∀ x : Plane, ∫⁻ b, residualNorm S.η S.r₀ x b ^ (4 : ℝ) ∂S.μ ≤ m) →
    ∀ (φ : Plane → Plane) (B : ℝ), IsCkTest 2 1 (openSquare (latticePoint z) 4) B φ →
      eLpNorm (S.trueInt φ) 4 S.μ ≤ ENNReal.ofReal (K * B) * m ^ (1 / 4 : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_op_le 1
  refine ⟨32 * K, by positivity, fun S z hη hr hσ' m hm φ B hφ => ?_⟩
  have hσ : |S.σ - 1| ≤ 1 := abs_le.2 ⟨by linarith [hσ'.1], by linarith [hσ'.2]⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (by simpa using hφ.bound 0 (by norm_num) 0)
  set V := openSquare (latticePoint z) 4
  have h4 := measurable_fourth hC hη hr
  have h1 : ∀ b : Drift, ‖S.trueInt φ b‖ₑ ≤ ENNReal.ofReal (16 * (K * B)) *
      (∫⁻ y in V, ‖S.trueField b y‖ₑ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := fun b => by
    have hc := continuous_trueField hC hη hr b
    have hi : IntegrableOn (S.trueField b) V :=
      (hc.continuousOn.integrableOn_compact
        (Spaces.isBounded_openSquare _ _).isCompact_closure).mono_set subset_closure
    have h2 := hK S.σ hσ _ B φ hφ _ hi
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    calc _ = ENNReal.ofReal (K * B) * ∫⁻ y in V, ‖S.trueField b y‖ₑ := by
          rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_norm_eq_lintegral_enorm hi]
      _ ≤ ENNReal.ofReal (K * B) *
          (16 * (∫⁻ y in V, ‖S.trueField b y‖ₑ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) := by
          gcongr
          exact lintegral_square_le _ hc.measurable.enorm
      _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16), ENNReal.ofReal_ofNat,
            mul_left_comm, mul_assoc]
  have h2 : ∀ (b : Drift) (y : Plane),
      ‖S.trueField b y‖ₑ ≤ residualNorm S.η S.r₀ (S.r₀ • y) b := fun b y => by
    rw [trueField_apply]
    refine le_trans ?_ le_self_add
    exact le_iSup₂ (f := fun x (_ : x ∈ openSquare (S.r₀ • y) S.r₀) =>
      ‖S.r₀ • residual S.η b S.r₀ x‖ₑ) (S.r₀ • y) fun i => by simpa using hr
  have h3 : ∫⁻ b, (∫⁻ y in V, ‖S.trueField b y‖ₑ ^ (4 : ℝ)) ∂S.μ ≤ 16 * m := by
    rw [lintegral_lintegral_swap h4.aemeasurable]
    calc _ ≤ ∫⁻ y in V, m := lintegral_mono fun y =>
          (lintegral_mono fun b => ENNReal.rpow_le_rpow (h2 b y) (by norm_num)).trans (hm _)
      _ = _ := by
          rw [setLIntegral_const, Norms.volume_openSquare _ (by norm_num), mul_comm]
          norm_num
  have h16 : (16 : ℝ≥0∞) ^ (1 / 4 : ℝ) = 2 := by
    rw [show (16 : ℝ≥0∞) = 2 ^ (4 : ℝ) by norm_num, rpow_quarter]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (measurable_trueInt hC hη hr hφ.contDiff).aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  calc (∫⁻ b, ‖S.trueInt φ b‖ₑ ^ (4 : ℝ) ∂S.μ) ^ (1 / 4 : ℝ)
      ≤ (∫⁻ b, ENNReal.ofReal (16 * (K * B)) ^ (4 : ℝ) *
          (∫⁻ y in V, ‖S.trueField b y‖ₑ ^ (4 : ℝ)) ∂S.μ) ^ (1 / 4 : ℝ) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun b => ?_) (by norm_num)
        refine (ENNReal.rpow_le_rpow (h1 b) (by norm_num)).trans (le_of_eq ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num
    _ ≤ (ENNReal.ofReal (16 * (K * B)) ^ (4 : ℝ) * (16 * m)) ^ (1 / 4 : ℝ) := by
        rw [lintegral_const_mul _ h4.lintegral_prod_right]
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_quarter,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h16, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- Hölder's inequality on an event. -/
lemma eLpNorm_indicator_le {μ : Measure Drift} {G : Set Drift} (hG : MeasurableSet G)
    {f : Drift → ℝ} (hf : Measurable f) :
    eLpNorm (G.indicator f) 2 μ ≤ eLpNorm f 4 μ * μ G ^ (1 / 4 : ℝ) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hG]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 4) (by norm_num)
    hf.aestronglyMeasurable).trans ?_
  rw [Measure.restrict_apply_univ]
  norm_num only [ENNReal.toReal_ofNat]
  gcongr
  exact Measure.restrict_le_self

/-- The conditional probability of the complement of `𝒢(□_z)`. -/
@[expose] noncomputable def badProb (S : Scales) (z : Fin 2 → ℤ) (b : Drift) : ℝ :=
  (Drift.condLaw S.μ (S.haloAt z) (Drift.cut (S.haloAt z) b)).real (S.good z)ᶜ

lemma measurable_badProb {z : Fin 2 → ℤ} (hG : MeasurableSet (S.good z)) :
    Measurable (badProb S z) :=
  ((Kernel.measurable_coe _ hG.compl).comp
    (Drift.continuous_cut (measurableSet_haloAt S z)).measurable).ennreal_toReal

/-- The second moment of the conditional probability is at most its expectation. -/
lemma eLpNorm_badProb_le (hL : Residual.LocalMean.Stmt) {z : Fin 2 → ℤ}
    (hG : MeasurableSet (S.good z)) :
    eLpNorm (badProb S z) 2 S.μ ≤ S.μ (S.good z)ᶜ ^ (1 / 2 : ℝ) := by
  obtain ⟨-, -, -, -, h⟩ := hL ℝ S.μ (S.haloAt z) (S.good z)ᶜ (measurableSet_haloAt S z) hG.compl
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (measurable_badProb hG).aestronglyMeasurable, ← h]
  norm_num only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun b => ?_) (by norm_num)
  have e : ‖badProb S z b‖ₑ =
      Drift.condLaw S.μ (S.haloAt z) (Drift.cut (S.haloAt z) b) (S.good z)ᶜ := by
    rw [badProb, Real.enorm_of_nonneg measureReal_nonneg, ofReal_measureReal]
  rw [e]
  refine (ENNReal.rpow_le_rpow_of_exponent_ge prob_le_one (by norm_num : (1 : ℝ) ≤ 2)).trans ?_
  rw [ENNReal.rpow_one]

end PlanarDrift.LeadingLocal
