module

public import PlanarDrift.Statements.Model.Resolvent
public import PlanarDrift.Proofs.Bg.Kernels.Radial
public import PlanarDrift.Proofs.Model.KilledA.Sum

/-! The profile `(1 + log⁺ |w|⁻¹) e^{-c|w|}` of the bound in `Resolvent.Kernel`: its integrals, and
their change under a scaling (§5.1). -/

public section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

/-- The profile of the bound of the kernels at the unit length. -/
@[expose] noncomputable def prof (c : ℝ) (w : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + Real.posLog ‖w‖⁻¹) * Real.exp (-(c * ‖w‖)))

variable {c s : ℝ}

theorem measurable_prof (c : ℝ) : Measurable (prof c) := by
  have h : Measurable fun w : Plane => Real.posLog ‖w‖⁻¹ :=
    Real.continuous_posLog.measurable.comp measurable_norm.inv
  exact ((measurable_const.add h).mul (by fun_prop)).ennreal_ofReal

theorem prof_neg (c : ℝ) (w : Plane) : prof c (-w) = prof c w := by simp [prof]

theorem prof_sub_comm (c s : ℝ) (x y : Plane) : prof c (s • (x - y)) = prof c (s • (y - x)) := by
  rw [← prof_neg, ← smul_neg, neg_sub]

private theorem posLog_le_sqrt {t : ℝ} (ht : 0 ≤ t) : Real.posLog t ≤ 2 * √t := by
  have h1 : t = √t ^ 2 := (Real.sq_sqrt ht).symm
  have h2 := Real.posLog_le_abs √t
  rw [abs_of_nonneg (Real.sqrt_nonneg t)] at h2
  calc Real.posLog t = Real.posLog (√t ^ 2) := by rw [← h1]
    _ = 2 * Real.posLog √t := by rw [Real.posLog_pow]; norm_num
    _ ≤ _ := by linarith

private theorem size_sq_le (t : ℝ) (ht : 0 ≤ t) : (1 + Real.posLog t) ^ 2 ≤ 2 + 8 * t := by
  have h1 := posLog_le_sqrt ht
  have h2 : 0 ≤ Real.posLog t := Real.posLog_nonneg
  have h3 := Real.sq_sqrt ht
  nlinarith [sq_nonneg (Real.posLog t - 1), Real.sqrt_nonneg t]

private theorem lintegral_major_lt_top (hc : 0 < c) :
    ∫⁻ w : Plane, ENNReal.ofReal ((2 + 8 * ‖w‖⁻¹) * Real.exp (-(c * ‖w‖))) < ∞ := by
  have h0 := Kernels.integrable_norm_rpow_mul_exp (a := 0) (by norm_num) hc
  have h1 := Kernels.integrable_norm_rpow_mul_exp (a := 1) (by norm_num) hc
  refine Integrable.lintegral_lt_top (((h0.const_mul 2).add (h1.const_mul 8)).congr
    (.of_forall fun w => ?_))
  simp only [Pi.add_apply, neg_zero, Real.rpow_zero, Real.rpow_neg_one]
  ring

theorem lintegral_prof_lt_top (hc : 0 < c) : ∫⁻ w, prof c w < ∞ := by
  refine (lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_).trans_lt (lintegral_major_lt_top hc)
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  have h1 := size_sq_le ‖w‖⁻¹ (by positivity)
  have h2 : 0 ≤ Real.posLog ‖w‖⁻¹ := Real.posLog_nonneg
  nlinarith

theorem lintegral_prof_sq_lt_top (hc : 0 < c) : ∫⁻ w, prof c w ^ 2 < ∞ := by
  refine (lintegral_mono fun w => ?_).trans_lt (lintegral_major_lt_top (c := 2 * c) (by positivity))
  have h2 : 0 ≤ Real.posLog ‖w‖⁻¹ := Real.posLog_nonneg
  rw [prof, ← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul (size_sq_le ‖w‖⁻¹ (by positivity)) (le_of_eq ?_)
    (Real.exp_nonneg _) (by positivity))
  congr 1
  push_cast
  ring

/-- A change of variables. -/
theorem lintegral_smul_eq (hs : 0 < s) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f (s • w) = ENNReal.ofReal (s ^ 2)⁻¹ * ∫⁻ w, f w := by
  have h := Spaces.map_affine_restrict 0 hs.ne' univ
  rw [preimage_univ, Measure.restrict_univ] at h
  have h1 : Measurable fun w : Plane => 0 + s • w := by fun_prop
  have h2 := lintegral_map (μ := volume) hf h1
  rw [h, lintegral_smul_measure] at h2
  simpa using h2.symm

theorem lintegral_smul_sub_eq (hs : 0 < s) {f : Plane → ℝ≥0∞} (hf : Measurable f) (x : Plane) :
    ∫⁻ y, f (s • (x - y)) = ENNReal.ofReal (s ^ 2)⁻¹ * ∫⁻ w, f w := by
  rw [← lintegral_smul_eq hs hf]
  exact lintegral_sub_left_eq_self (fun w => f (s • w)) x

/-- The profile decreases if the length decreases. -/
theorem prof_smul_le (hc : 0 ≤ c) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (w : Plane) :
    prof c (t • w) ≤ prof c (s • w) := by
  have ht := hs.trans_le hst
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le]
  have h2 : 0 ≤ Real.posLog (s * ‖w‖)⁻¹ := Real.posLog_nonneg
  gcongr
  exact (by norm_num : (-1 : ℝ) ≤ 0).trans (by positivity)

/-- The profile at a distance from zero. -/
theorem prof_smul_le_exp (hc : 0 ≤ c) {δ : ℝ} (hs : 0 < s) (hsδ : 1 ≤ s * δ)
    {w : Plane} (hw : δ ≤ ‖w‖) : prof c (s • w) ≤ ENNReal.ofReal (Real.exp (-(c * (s * δ)))) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : s * δ ≤ ‖s • w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    gcongr
  have h2 : Real.posLog ‖s • w‖⁻¹ = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (hsδ.trans h1)
  rw [h2, add_zero, one_mul]
  gcongr

/-- The mass of the profile far from zero tends to zero with the length. -/
theorem tendsto_lintegral_prof_tail (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) {sj : ℕ → ℝ}
    (hs : ∀ᶠ j in atTop, 0 < sj j) (hsj : Tendsto sj atTop atTop) (x : Plane) :
    Tendsto (fun j => ENNReal.ofReal (sj j ^ 2) *
      ∫⁻ y in (Metric.ball x δ)ᶜ, prof c (sj j • (x - y))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => ∫⁻ w, {w : Plane | sj j * δ ≤ ‖w‖}.indicator (prof c) w) atTop
      (𝓝 (∫⁻ _ : Plane, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence (prof c)
      (fun j => (measurable_prof c).indicator (measurableSet_le measurable_const measurable_norm))
      (fun j => .of_forall fun w => indicator_le_self _ _ w) (lintegral_prof_lt_top hc).ne
      (.of_forall fun w => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hsj.atTop_mul_const hδ).eventually_gt_atTop ‖w‖] with j hj
    exact (indicator_of_notMem (s := {w : Plane | sj j * δ ≤ ‖w‖}) (not_le.2 hj) (prof c)).symm
  rw [lintegral_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hs] with j hj
  have hm : Measurable ({w : Plane | sj j * δ ≤ ‖w‖}.indicator (prof c)) :=
    (measurable_prof c).indicator (measurableSet_le measurable_const measurable_norm)
  have h2 := lintegral_smul_sub_eq hj hm x
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet.compl]
  have h3 : ∀ y, {w : Plane | sj j * δ ≤ ‖w‖}.indicator (prof c) (sj j • (x - y)) =
      (Metric.ball x δ)ᶜ.indicator (fun y => prof c (sj j • (x - y))) y := fun y => by
    have h4 : sj j • (x - y) ∈ {w : Plane | sj j * δ ≤ ‖w‖} ↔ y ∈ (Metric.ball x δ)ᶜ := by
      rw [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hj.le, mem_compl_iff, Metric.mem_ball,
        not_lt, dist_comm, dist_eq_norm]
      exact mul_le_mul_iff_right₀ hj
    by_cases hy : y ∈ (Metric.ball x δ)ᶜ
    · rw [indicator_of_mem hy, indicator_of_mem (h4.2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun h => hy (h4.1 h)]
  simp only [h3] at h2
  rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

end PlanarDrift.KilledAux
