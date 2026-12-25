module

public import PlanarDrift.Proofs.Bg.Spaces.Test
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! For the target `Bg.WeakPotential`, node `b.h1` (§6.2): small translations and dilations of a
field in `L²` are close to it in `L²`, and so are their averages. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PlanarDrift.Spaces

/-- The square of the norm in `L²` as an integral. -/
theorem eLpNorm_two_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf

/-- Minkowski's inequality for an average of functions in `L²`. -/
theorem eLpNorm_integral_le {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [SFinite μ] {ν : Measure β}
    [IsProbabilityMeasure ν] {h : α → β → E} (hm : StronglyMeasurable (Function.uncurry h))
    {ε : ℝ≥0∞} (hε : ∀ᵐ t ∂ν, eLpNorm (fun x => h x t) 2 μ ≤ ε) :
    eLpNorm (fun x => ∫ t, h x t ∂ν) 2 μ ≤ ε := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 ?_
  rw [eLpNorm_two_sq (hm.integral_prod_right (ν := ν)).aestronglyMeasurable]
  have h1 : ∀ x, ‖∫ t, h x t ∂ν‖ₑ ^ 2 ≤ ∫⁻ t, ‖h x t‖ₑ ^ 2 ∂ν := fun x => by
    have hx : AEStronglyMeasurable (h x) ν :=
      (hm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    rw [← eLpNorm_two_sq hx]
    refine pow_le_pow_left₀ zero_le ((enorm_integral_le_lintegral_enorm _).trans ?_) 2
    rw [← eLpNorm_one_eq_lintegral_enorm hx]
    exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  calc ∫⁻ x, ‖∫ t, h x t ∂ν‖ₑ ^ 2 ∂μ ≤ ∫⁻ x, ∫⁻ t, ‖h x t‖ₑ ^ 2 ∂ν ∂μ := lintegral_mono h1
    _ = ∫⁻ t, ∫⁻ x, ‖h x t‖ₑ ^ 2 ∂μ ∂ν :=
        lintegral_lintegral_swap (hm.enorm.pow_const 2).aemeasurable
    _ ≤ ∫⁻ _, ε ^ 2 ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hε] with t ht
        have hx : StronglyMeasurable fun x => h x t := hm.comp_measurable measurable_prodMk_right
        rw [← eLpNorm_two_sq hx.aestronglyMeasurable]
        exact pow_le_pow_left₀ zero_le ht 2
    _ = ε ^ 2 := by simp

/-- The norm in `L²` of a function composed with a dilation by a factor at least `1/2`. -/
theorem eLpNorm_comp_affine_le (k : Plane → Plane)
    (a : Plane) {s : ℝ} (hs : 1 / 2 ≤ s) :
    eLpNorm (fun x => k (a + s • x)) 2 volume ≤ 4 * eLpNorm k 2 volume := by
  have hs0 : s ≠ 0 := by linarith
  have hme : MeasurableEmbedding fun y : Plane => a + s • y :=
    ((Homeomorph.smulOfNeZero s hs0).trans (Homeomorph.addLeft a)).measurableEmbedding
  have h : Measure.map (fun y : Plane => a + s • y) volume =
      ENNReal.ofReal (s ^ 2)⁻¹ • (volume : Measure Plane) := by
    have e : (fun y : Plane => a + s • y) = (fun x => a + x) ∘ fun y => s • y := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul volume hs0,
      Measure.map_smul, map_add_left_eq_self, finrank_euclideanSpace_fin,
      abs_of_nonneg (by positivity)]
    fun_prop
  have h1 : eLpNorm (fun x => k (a + s • x)) 2 volume =
      eLpNorm k 2 (Measure.map (fun y : Plane => a + s • y) volume) :=
    hme.eLpNorm_map_measure.symm
  have hc : ENNReal.ofReal (s ^ 2)⁻¹ ≤ 4 := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp]
    refine ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ (by norm_num) ?_)
    nlinarith
  rw [h1, h, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne',
    smul_eq_mul]
  gcongr
  refine (ENNReal.rpow_le_rpow hc (by simp)).trans ?_
  refine (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (z := 1) ?_).trans (by simp)
  norm_num

/-- Small translations and dilations are close to the identity in `L²` of a bounded set. -/
theorem exists_eLpNorm_shift_sub_le {F : Plane → Plane} (hF : MemLp F 2 volume) {S : Set Plane}
    (hSm : MeasurableSet S) (hS : Bornology.IsBounded S) (z : Plane) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : ℝ) (t : Plane), |s - 1| < δ → ‖t‖ < δ →
      eLpNorm (fun x => F (z + s • (x - z) - t) - F x) 2 (volume.restrict S) ≤ ε := by
  obtain ⟨ε', hε'0, hε'⟩ : ∃ ε' : ℝ≥0∞, ε' ≠ 0 ∧ 4 * ε' + (ε' + ε') ≤ ε := by
    refine ⟨ε / 6, (ENNReal.div_pos hε (by simp)).ne', le_of_eq ?_⟩
    rw [← two_mul, ← add_mul, show (4 : ℝ≥0∞) + 2 = 6 by norm_num]
    exact ENNReal.mul_div_cancel (by simp) (by simp)
  obtain ⟨g, hgc, hFg, hg, hgm⟩ := hF.exists_hasCompactSupport_eLpNorm_sub_le (by simp) hε'0
  have hfin : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS.measure_lt_top⟩
  obtain ⟨R, hR0, hR⟩ := hS.exists_pos_norm_le
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧
      (volume.restrict S) univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal κ ≤ ε' := by
    have hK : (volume.restrict S) univ ^ (2 : ℝ≥0∞).toReal⁻¹ ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by simp) (measure_ne_top _ _)
    have ht : Tendsto (fun κ : ℝ => (volume.restrict S) univ ^ (2 : ℝ≥0∞).toReal⁻¹ *
        ENNReal.ofReal κ) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h1 : Tendsto ENNReal.ofReal (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hK)
    obtain ⟨κ, h1, h2⟩ := ((ht.eventually_le_const (pos_iff_ne_zero.2 hε'0)).and
      self_mem_nhdsWithin).exists
    exact ⟨κ, h2, h1⟩
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hg) κ hκ0
  have hD : 0 < R + ‖z‖ + 1 := by positivity
  refine ⟨min (1 / 2) (δ / (R + ‖z‖ + 1)), by positivity, fun s t hs ht => ?_⟩
  have hs1 : 1 / 2 ≤ s := by
    have := (abs_lt.1 (hs.trans_le (min_le_left _ _))).1
    linarith
  set a : Plane := z - s • z - t with ha
  have hax : ∀ x, z + s • (x - z) - t = a + s • x := fun x => by
    rw [ha, smul_sub]; abel
  simp only [hax]
  have hme : MeasurableEmbedding fun y : Plane => a + s • y :=
    ((Homeomorph.smulOfNeZero s (by linarith)).trans (Homeomorph.addLeft a)).measurableEmbedding
  have b1 : eLpNorm (fun x => (F - g) (a + s • x)) 2 (volume.restrict S) ≤ 4 * ε' :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((eLpNorm_comp_affine_le (F - g) a hs1).trans (by gcongr))
  have b2 : eLpNorm (fun x => g (a + s • x) - g x) 2 (volume.restrict S) ≤ ε' := by
    refine (eLpNorm_le_of_ae_bound (C := κ) ((hg.comp (by fun_prop)).sub hg).aestronglyMeasurable
      ((ae_restrict_iff' hSm).2 (Eventually.of_forall fun x hx => ?_))).trans hκ
    change ‖g (a + s • x) - g x‖ ≤ κ
    rw [← dist_eq_norm]
    refine (hδ ?_).le
    have e1 : a + s • x - x = (s - 1) • (x - z) - t := by
      rw [ha, smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
    have e2 : ‖x - z‖ ≤ R + ‖z‖ := (norm_sub_le _ _).trans (by linarith [hR x hx])
    set d := δ / (R + ‖z‖ + 1) with hd
    have e3 : |s - 1| < d := hs.trans_le (min_le_right _ _)
    have e4 : ‖t‖ < d := ht.trans_le (min_le_right _ _)
    have e5 : d * (R + ‖z‖ + 1) = δ := div_mul_cancel₀ _ hD.ne'
    have hd0 : 0 < d := (abs_nonneg _).trans_lt e3
    have e6 : |s - 1| * ‖x - z‖ ≤ d * (R + ‖z‖) :=
      mul_le_mul e3.le e2 (norm_nonneg _) hd0.le
    rw [dist_eq_norm, e1]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith
  have b3 : eLpNorm (g - F) 2 (volume.restrict S) ≤ ε' := by
    rw [eLpNorm_sub_comm]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hFg
  have e : (fun x => F (a + s • x) - F x) = (fun x => (F - g) (a + s • x)) +
      ((fun x => g (a + s • x) - g x) + (g - F)) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  rw [e]
  exact (eLpNorm_add_le one_le_two).trans
    ((add_le_add b1 ((eLpNorm_add_le one_le_two).trans (add_le_add b2 b3))).trans hε')

end PlanarDrift.Spaces
