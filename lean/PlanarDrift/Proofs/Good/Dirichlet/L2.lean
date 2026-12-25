module

public import PlanarDrift.Proofs.Elliptic.NormsApi
public import PlanarDrift.Proofs.Bg.Triadic.CellMean
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Frac

/-! Tools for Proposition 4.6 (§8.2): the norm of `L²(V)` for functions with values in
`[0,∞]`, in the form in which it occurs in `Good.WhitneyPairing.Stmt`. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.WDir

/-- The norm of `L²(V)` of a function with values in `[0,∞]`. -/
@[expose] noncomputable def l2 (V : Set Plane) (a : Plane → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x in V, a x ^ 2) ^ (1 / 2 : ℝ)

variable {V W : Set Plane} {a b : Plane → ℝ≥0∞} {E : Type*} [NormedAddCommGroup E]

lemma sq_rpow_half (t : ℝ≥0∞) : (t ^ 2) ^ (1 / 2 : ℝ) = t := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma l2_sq (V : Set Plane) (a : Plane → ℝ≥0∞) : l2 V a ^ 2 = ∫⁻ x in V, a x ^ 2 :=
  NormsGrid.rpow_half_sq _

lemma l2_mono_ae (h : ∀ᵐ x ∂volume.restrict V, a x ≤ b x) : l2 V a ≤ l2 V b :=
  ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun _ hx => pow_le_pow_left' hx 2)) (by norm_num)

lemma l2_mono (hV : MeasurableSet V) (h : ∀ x ∈ V, a x ≤ b x) : l2 V a ≤ l2 V b :=
  l2_mono_ae ((ae_restrict_iff' hV).2 (.of_forall h))

lemma l2_mono_set (h : V ⊆ W) (a : Plane → ℝ≥0∞) : l2 V a ≤ l2 W a :=
  ENNReal.rpow_le_rpow (lintegral_mono_set h) (by norm_num)

lemma l2_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (a : Plane → ℝ≥0∞) :
    l2 V (fun x => c * a x) = c * l2 V a := by
  simp only [l2, mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_rpow_half]

lemma l2_add_le (ha : AEMeasurable a (volume.restrict V))
    (hb : AEMeasurable b (volume.restrict V)) :
    l2 V (fun x => a x + b x) ≤ l2 V a + l2 V b := by
  have h := ENNReal.lintegral_Lp_add_le ha hb (p := 2) (by norm_num)
  simpa only [l2, Pi.add_apply, ENNReal.rpow_two] using h

lemma eLpNorm_eq_l2 {f : Plane → E} (hf : AEStronglyMeasurable f (volume.restrict V)) :
    eLpNorm f 2 (volume.restrict V) = l2 V (fun x => ‖f x‖ₑ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, l2]

lemma l2_enorm_ne_top {f : Plane → E} (hf : MemLp f 2 (volume.restrict V)) :
    l2 V (fun x => ‖f x‖ₑ) ≠ ∞ := by
  rw [← eLpNorm_eq_l2 hf.aestronglyMeasurable]; exact hf.eLpNorm_ne_top

lemma l2_enorm_eq {f : Plane → E} (hf : MemLp f 2 (volume.restrict V)) :
    l2 V (fun x => ‖f x‖ₑ) = ENNReal.ofReal √(∫ x in V, ‖f x‖ ^ 2) := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (by norm_num), ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (by norm_num))
    (.of_forall fun _ => sq_nonneg _), l2]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The averages on a square, in units of the side. -/
lemma mul_avgNorm {y : Plane} {l : ℝ} (hl : 0 < l) {f : Plane → E}
    (hf : AEStronglyMeasurable f (volume.restrict (openSquare y l))) :
    ENNReal.ofReal l * avgNorm 2 y l f = l2 (openSquare y l) (fun x => ‖f x‖ₑ) := by
  have h0 : ENNReal.ofReal (l ^ 2)⁻¹ ≠ 0 := by simpa using by positivity
  rw [avgNorm, Triadic.squareMeasure_eq_smul y hl, eLpNorm_smul_measure_of_ne_zero h0,
    eLpNorm_eq_l2 hf, smul_eq_mul, ← mul_assoc]
  have h1 : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by
    rw [ENNReal.toReal_div]; norm_num
  rw [h1, ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul hl.le,
    ← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_sq hl.le, mul_inv_cancel₀ hl.ne',
    ENNReal.ofReal_one, one_mul]

/-- The inequality of Cauchy and Schwarz. -/
lemma lintegral_mul_le_l2 (ha : AEMeasurable a (volume.restrict V))
    (hb : AEMeasurable b (volume.restrict V)) : ∫⁻ x in V, a x * b x ≤ l2 V a * l2 V b := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict V)
    Real.HolderConjugate.two_two ha hb
  simpa only [l2, Pi.mul_apply, ENNReal.rpow_two] using h

lemma ofReal_abs_integral_inner_le [InnerProductSpace ℝ E] {f g : Plane → E}
    (hf : AEStronglyMeasurable f (volume.restrict V))
    (hg : AEStronglyMeasurable g (volume.restrict V)) :
    ENNReal.ofReal |∫ x in V, ⟪f x, g x⟫| ≤
      l2 V (fun x => ‖f x‖ₑ) * l2 V (fun x => ‖g x‖ₑ) := by
  rw [← Real.enorm_eq_ofReal_abs]
  exact (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun x =>
    enorm_inner_le_enorm _ _).trans (lintegral_mul_le_l2 hf.enorm hg.enorm))

lemma ofReal_abs_integral_mul_le {f g : Plane → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict V))
    (hg : AEStronglyMeasurable g (volume.restrict V)) :
    ENNReal.ofReal |∫ x in V, f x * g x| ≤
      l2 V (fun x => ‖f x‖ₑ) * l2 V (fun x => ‖g x‖ₑ) := by
  rw [← Real.enorm_eq_ofReal_abs]
  exact (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun x =>
    (enorm_mul _ _).le).trans (lintegral_mul_le_l2 hf.enorm hg.enorm))

/-- The inequality of Cauchy and Schwarz for series. -/
lemma tsum_mul_le_l2 {ι : Type*} (f g : ι → ℝ≥0∞) :
    ∑' i, f i * g i ≤ (∑' i, f i ^ 2) ^ (1 / 2 : ℝ) * (∑' i, g i ^ 2) ^ (1 / 2 : ℝ) := by
  let _ : MeasurableSpace ι := ⊤
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ι)
    Real.HolderConjugate.two_two (f := f) (g := g) measurable_from_top.aemeasurable
    measurable_from_top.aemeasurable
  simpa only [lintegral_count, Pi.mul_apply, ENNReal.rpow_two] using h

end PlanarDrift.WDir
