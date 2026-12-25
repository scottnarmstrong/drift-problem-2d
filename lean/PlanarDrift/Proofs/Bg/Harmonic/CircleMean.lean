module

public import PlanarDrift.Statements.Bg.Harmonic
public import PlanarDrift.Proofs.Bg.Harmonic.LogPolar
public import PlanarDrift.Proofs.Bg.Harmonic.CircleOde
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! `Bg.CircleMean` (§11.3, §12.3): the mean of a solution of `Δv = μv` over a circle, and its
integral against a radial weight. -/

public section

open MeasureTheory Set Filter Topology
open scoped Real Laplacian

namespace PlanarDrift.Harmonic

private theorem abs_integral_angle_le {f : ℝ → ℝ} {C : ℝ} (h : ∀ θ, |f θ| ≤ C) :
    |∫ θ in (-π)..π, f θ| ≤ C * (2 * π) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π) (f := f)
    (fun θ _ => h θ)
  rwa [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)] at this

private theorem coeff_zero (v : Plane → ℝ) (y : Plane) (x : ℝ) :
    coeff v y 0 0 x = ∫ θ in (-π)..π, v (pt y x θ) := by
  simp [coeff]

private theorem coeffD_zero (v : Plane → ℝ) (y : Plane) (x : ℝ) :
    coeffD v y 0 0 x = ∫ θ in (-π)..π, fderiv ℝ v (pt y x θ) (Real.exp x • ang θ) := by
  simp [coeffD]

theorem norm_smul_ang {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) : ‖s • ang θ‖ = s := by
  rw [norm_smul, norm_ang, mul_one, Real.norm_of_nonneg hs]

/-- The mean over a circle of a solution of `Δv = μv`. -/
theorem integral_circle {U : Set Plane} {μ : ℝ} {v : Plane → ℝ} {y : Plane} {R : ℝ}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) (heq : ∀ x ∈ U, Δ v x = μ * v x)
    (hR : Metric.closedBall y R ⊆ U) {s : ℝ} (hs : s ∈ Ioo 0 R) :
    ∫ θ in (-π)..π, v (y + s • ang θ) = 2 * π * v y * ∑' n, besselTerm μ s n := by
  have hR0 : 0 < R := hs.1.trans hs.2
  have hyU : y ∈ U := hR (Metric.mem_closedBall_self hR0.le)
  have hpt : ∀ s, 0 < s → ∀ θ, pt y (Real.log s) θ = y + s • ang θ := fun s hs θ => by
    rw [pt, Real.exp_log hs]
  have hmem : ∀ s, 0 ≤ s → s ≤ R → ∀ θ, y + s • ang θ ∈ Metric.closedBall y R := fun s h0 h1 θ => by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_ang h0]; exact h1
  have hSU : ∀ x ∈ Iio (Real.log R), ∀ θ, pt y x θ ∈ U := fun x hx θ => by
    refine hR (hmem _ (Real.exp_pos x).le ?_ θ)
    exact ((Real.lt_log_iff_exp_lt hR0).1 hx).le
  have hlog : ∀ s ∈ Ioo 0 R, Real.log s ∈ Iio (Real.log R) := fun s hs =>
    Real.log_lt_log hs.1 hs.2
  have hc : IsCompact (Metric.closedBall y R) := isCompact_closedBall y R
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn (hv.continuousOn.mono hR)
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn
    ((hv.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono hR)
  have h := ode_solution (R := R) (μ := μ) (c := 2 * π * v y) (K := K * (2 * π))
    (m := fun s => coeff v y 0 0 (Real.log s)) (p := fun s => coeffD v y 0 0 (Real.log s))
    (fun s hs => ?_) (fun s hs => ?_) ?_ ?_ (fun s hs => ?_) hs
  · simpa only [coeff_zero, hpt s hs.1] using h
  · exact (hasDerivAt_coeff hU hv isOpen_Iio hSU 0 0 (hlog s hs)).comp s
      (Real.hasDerivAt_log hs.1.ne')
  · refine ((hasDerivAt_coeffD hU hv isOpen_Iio hSU 0 0 (hlog s hs)).comp s
      (Real.hasDerivAt_log hs.1.ne')).congr_deriv ?_
    have e : ∫ θ in (-π)..π, Real.cos (((0 : ℤ) : ℝ) * θ - 0) * Δ v (pt y (Real.log s) θ) =
        μ * coeff v y 0 0 (Real.log s) := by
      rw [coeff, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [heq _ (hSU _ (hlog s hs) θ)]
      ring
    have hs0 := hs.1.ne'
    rw [e, Real.exp_log hs.1]
    push_cast
    field_simp
    ring
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ z in 𝓝 y, |v z - v y| < ε / (4 * π) := by
      have := Metric.tendsto_nhds.1 ((hv.continuousOn.continuousAt (hU.mem_nhds hyU)).tendsto)
        (ε / (4 * π)) (by positivity)
      exact this
    obtain ⟨δ, hδ, hδv⟩ := Metric.eventually_nhds_iff_ball.1 h1
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hR0)] with s hs
    have hsR := hs.2.trans_le (min_le_right _ _)
    have hsδ := hs.2.trans_le (min_le_left _ _)
    have hcont : Continuous fun θ => v (y + s • ang θ) := by
      refine hv.continuousOn.comp_continuous ?_ fun θ => hR (hmem s hs.1.le hsR.le θ)
      have := continuous_ang
      fun_prop
    have e : coeff v y 0 0 (Real.log s) - 2 * π * v y =
        ∫ θ in (-π)..π, (v (y + s • ang θ) - v y) := by
      rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, coeff_zero]
      simp only [hpt s hs.1, smul_eq_mul]
      ring
    rw [Real.dist_eq, e]
    refine (abs_integral_angle_le (C := ε / (4 * π)) fun θ => (hδv _ ?_).le).trans_lt ?_
    · rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul_ang hs.1.le]
    · have := Real.pi_pos
      field_simp
      linarith
  · have h0 : Tendsto (fun s : ℝ => D * s * (2 * π)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => D * s * (2 * π) := by fun_prop
      have h1 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h1
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Ioo_mem_nhdsGT hR0] with s hs
    rw [coeffD_zero, Real.norm_eq_abs]
    refine abs_integral_angle_le fun θ => ?_
    rw [hpt s hs.1, Real.exp_log hs.1]
    refine ((fderiv ℝ v (y + s • ang θ)).le_opNorm (s • ang θ)).trans ?_
    rw [norm_smul_ang hs.1.le]
    exact mul_le_mul_of_nonneg_right (hD _ (hmem s hs.1.le hs.2.le θ)) hs.1.le
  · simp only [coeff_zero, hpt s hs.1]
    exact abs_integral_angle_le fun θ => hK _ (hmem s hs.1.le hs.2.le θ)

theorem measurable_bessel (μ : ℝ) : Measurable fun s => ∑' n, besselTerm μ s n := by
  refine measurable_of_tendsto_metrizable (f := fun N s => ∑ n ∈ Finset.range N, besselTerm μ s n)
    (fun N => ?_) (tendsto_pi_nhds.2 fun s => (summable_besselTerm μ s).hasSum.tendsto_sum_nat)
  have : Continuous fun s => ∑ n ∈ Finset.range N, besselTerm μ s n := by
    unfold besselTerm; fun_prop
  exact this.measurable

theorem abs_bessel_le (μ : ℝ) {s R : ℝ} (hs : 0 ≤ s) (hR : s ≤ R) :
    |∑' n, besselTerm μ s n| ≤ ∑' n, (|μ| * R ^ 2 / 4) ^ n / n.factorial := by
  refine tsum_of_norm_bounded (f := besselTerm μ s)
    (Real.summable_pow_div_factorial (|μ| * R ^ 2 / 4)).hasSum fun n =>
      (abs_besselTerm_le μ s n).trans ?_
  gcongr

end PlanarDrift.Harmonic

namespace PlanarDrift

open Harmonic

/-- The mean value property with a term of order zero, §11.3 and §12.3. -/
theorem Bg.CircleMean.proof : Bg.CircleMean.Stmt := by
  intro U μ v y R w hU hv heq hR hw hwi
  have hterm : ∀ x : Plane, ∑' n : ℕ, (μ * ‖x - y‖ ^ 2 / 4) ^ n / (n.factorial : ℝ) ^ 2 =
      ∑' n, besselTerm μ ‖x - y‖ n := fun x => rfl
  simp only [hterm]
  have hw0 : ∀ x ∉ Metric.closedBall y R, w ‖x - y‖ = 0 := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    exact hw _ hx
  -- the products are integrable
  have hprod : ∀ (g : Plane → ℝ) (C : ℝ),
      AEStronglyMeasurable g (volume.restrict (Metric.closedBall y R)) →
      (∀ x ∈ Metric.closedBall y R, |g x| ≤ C) → Integrable fun x => w ‖x - y‖ * g x := by
    intro g C hg hC
    have e : (fun x => w ‖x - y‖ * g x) =
        fun x => w ‖x - y‖ * (Metric.closedBall y R).indicator g x := by
      funext x
      by_cases hx : x ∈ Metric.closedBall y R
      · rw [indicator_of_mem hx]
      · rw [hw0 x hx, zero_mul, zero_mul]
    rw [e]
    refine hwi.mul_bdd (c := |C|)
      ((aestronglyMeasurable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 hg)
      (.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall y R
    · rw [indicator_of_mem hx]; exact (hC x hx).trans (le_abs_self C)
    · rw [indicator_of_notMem hx, norm_zero]; exact abs_nonneg C
  have hvc := hv.continuousOn.mono hR
  obtain ⟨K, hK⟩ := (isCompact_closedBall y R).exists_bound_of_continuousOn hvc
  have i1 := hprod v K (hvc.aestronglyMeasurable Metric.isClosed_closedBall.measurableSet) hK
  have i2 := hprod (fun x => ∑' n, besselTerm μ ‖x - y‖ n) _
    ((measurable_bessel μ).comp (by fun_prop : Measurable fun x : Plane => ‖x - y‖)
      ).aestronglyMeasurable fun x hx => abs_bessel_le μ (norm_nonneg _)
        (by rwa [Metric.mem_closedBall, dist_eq_norm] at hx)
  rw [integral_polar i1 y, integral_polar i2 y, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r ≠ R :=
    ae_restrict_of_ae (Measure.ae_ne volume R)
  filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with r hr hr0
  have hr0' : (0 : ℝ) < r := hr0
  have hn : ∀ θ, ‖y + r • ang θ - y‖ = r := fun θ => by
    rw [add_sub_cancel_left, norm_smul_ang hr0'.le]
  simp only [hn, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  rcases lt_or_gt_of_ne hr with h | h
  · rw [integral_circle hU hv heq hR ⟨hr0', h⟩]
    ring
  · rw [hw r h]; ring

end PlanarDrift
