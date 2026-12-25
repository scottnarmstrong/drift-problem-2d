module

public import PlanarDrift.Proofs.Elliptic.SecondOrder.Compare
import PlanarDrift.Proofs.Model.Resolvent.Base

/-! Tools for `BC.SecondOrder` (§7.9): the part of second order as a double integral. Here
`x - w` is the point at which `h` is evaluated, and `x - w - z` the point at which `f` is evaluated.
The comparison with the resolvent holds for `f(y) = b(y)·(y-x)`: the disk of the cut-off
increases, as in `SmallA.exists_comparison`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.SecondOrder

open SmallA

variable {r : ℝ} {b : Plane → Plane}

/-- The double integral which is `G_r * (b·∇(G_r * f))` at `x`. -/
noncomputable def double (r : ℝ) (b : Plane → Plane) (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ q : Plane × Plane, smoothing r q.1 * ((r ^ 2)⁻¹ *
    (⟪b (x - q.1), ∇ (yukawa (r ^ 2)⁻¹) q.2⟫ * f (x - q.1 - q.2)))

theorem double_def (r : ℝ) (b : Plane → Plane) (f : Plane → ℝ) (x : Plane) :
    double r b f x = ∫ q : Plane × Plane, smoothing r q.1 * ((r ^ 2)⁻¹ *
      (⟪b (x - q.1), ∇ (yukawa (r ^ 2)⁻¹) q.2⟫ * f (x - q.1 - q.2))) := by rw [double]

/-- The function which dominates all integrands. -/
noncomputable def weight (r : ℝ) (q : Plane × Plane) : ℝ :=
  smoothing r q.1 * ((r ^ 2)⁻¹ * (‖∇ (yukawa (r ^ 2)⁻¹) q.2‖ * (‖q.1‖ + ‖q.2‖)))

theorem weight_def (r : ℝ) (q : Plane × Plane) : weight r q =
    smoothing r q.1 * ((r ^ 2)⁻¹ * (‖∇ (yukawa (r ^ 2)⁻¹) q.2‖ * (‖q.1‖ + ‖q.2‖))) := by
  rw [weight]

theorem integrable_weight (hr : 0 < r) : Integrable (weight r) := by
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  obtain ⟨_, _, h⟩ := exists_moments
  obtain ⟨h1, h2, -⟩ := h r hr
  have h3 := h1.mul_prod ((Kernels.integrable_gradient_yukawa hθ).norm)
  have h4 := (integrable_smoothing hr).mul_prod h2
  refine ((h3.add h4).const_mul (r ^ 2)⁻¹).congr (.of_forall fun q => ?_)
  simp only [Pi.add_apply, weight_def]
  ring

/-- The integrand of `double` is at most `weight`. -/
theorem abs_integrand_le (hb1 : ∀ x, ‖b x‖ ≤ 1) {f : Plane → ℝ} {x : Plane}
    (hfx : ∀ y, |f y| ≤ ‖y - x‖) (q : Plane × Plane) :
    ‖smoothing r q.1 * ((r ^ 2)⁻¹ *
      (⟪b (x - q.1), ∇ (yukawa (r ^ 2)⁻¹) q.2⟫ * f (x - q.1 - q.2)))‖ ≤ weight r q := by
  have h1 : ‖x - q.1 - q.2 - x‖ ≤ ‖q.1‖ + ‖q.2‖ := by
    rw [show x - q.1 - q.2 - x = -(q.1 + q.2) by abel, norm_neg]
    exact norm_add_le _ _
  have h2 : ‖⟪b (x - q.1), ∇ (yukawa (r ^ 2)⁻¹) q.2⟫‖ ≤ ‖∇ (yukawa (r ^ 2)⁻¹) q.2‖ :=
    (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb1 _))
  rw [weight_def, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (smoothing_nonneg r _),
    Real.norm_of_nonneg (by positivity : 0 ≤ (r ^ 2)⁻¹)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (smoothing_nonneg r _)
  exact mul_le_mul h2 ((hfx _).trans h1) (norm_nonneg _) (norm_nonneg _)

theorem measurable_integrand (hb : Measurable b) {f : Plane → ℝ} (hf : Measurable f) (x : Plane) :
    Measurable fun q : Plane × Plane => smoothing r q.1 * ((r ^ 2)⁻¹ *
      (⟪b (x - q.1), ∇ (yukawa (r ^ 2)⁻¹) q.2⟫ * f (x - q.1 - q.2))) := by
  have h1 : Measurable fun q : Plane × Plane => ⟪b (x - q.1), ∇ (yukawa (r ^ 2)⁻¹) q.2⟫ :=
    (continuous_inner (𝕜 := ℝ)).measurable.comp
      ((hb.comp (measurable_fst.const_sub x)).prodMk
        ((Res.measurable_gradient_yukawa _).comp measurable_snd))
  exact ((measurable_smoothing r).comp measurable_fst).mul
    ((h1.mul (hf.comp ((measurable_fst.const_sub x).sub measurable_snd))).const_mul _)

/-- `double` is the convolution, for a bounded function. -/
theorem conv_step_eq (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {f : Plane → ℝ}
    {M : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) {x : Plane}
    (hfx : ∀ y, |f y| ≤ ‖y - x‖) : conv r (step b r f) x = double r b f x := by
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  have hi : Integrable fun q : Plane × Plane => smoothing r q.1 * ((r ^ 2)⁻¹ *
      (⟪b (x - q.1), ∇ (yukawa (r ^ 2)⁻¹) q.2⟫ * f (x - q.1 - q.2))) :=
    (integrable_weight hr).mono' (measurable_integrand hb hf x).aestronglyMeasurable
      (.of_forall (abs_integrand_le hb1 hfx))
  rw [conv_eq, double_def, Measure.volume_eq_prod, integral_prod _ hi,
    ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [sub_sub_cancel]
  rw [integral_const_mul, step_def, (conv_facts hr hf hM).2.2]
  have h1 : Integrable fun z => ((r ^ 2)⁻¹ * f (x - w - z)) • ∇ (yukawa (r ^ 2)⁻¹) z :=
    (Kernels.integrable_gradient_yukawa hθ).bdd_smul ((r ^ 2)⁻¹ * M)
      ((hf.comp (measurable_id.const_sub _)).const_mul _).aestronglyMeasurable
      (.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hθ]
        exact mul_le_mul_of_nonneg_left (hM _) hθ.le)
  refine congrArg _ (((innerSL ℝ (b (x - w))).integral_comp_comm h1).symm.trans
    (integral_congr_ae (.of_forall fun z => ?_)))
  simp only [innerSL_apply_apply, inner_smul_right]
  ring

/-- §7.9 for `f(y) = b(y)·(y-x)`: the resolvent up to the third order. -/
theorem exists_second (hL : Resolvent.Law.Stmt) (hS : Resolvent.Solves.Stmt)
    (hU : Resolvent.Unique.Stmt) : ∃ C : ℝ, 0 < C ∧
    ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ 1 → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → ∀ x : Plane,
      |∫ y, ⟪b y, y - x⟫ ∂(resolventLaw η b r x) - (∫ y, smoothing r (x - y) * ⟪b y, y - x⟫) +
        r ^ 2 * η * double r b (fun y => ⟪b y, y - x⟫) x| ≤ C * (η ^ 2 * r ^ 3) := by
  obtain ⟨C, hC, h⟩ := exists_bounded_second hL hS hU
  obtain ⟨_, _, h1⟩ := exists_law_moments hL
  obtain ⟨_, _, h2⟩ := exists_moments
  refine ⟨C, hC, fun η r b hη hr hA hb hb1 x => ?_⟩
  set f : Plane → ℝ := fun y => ⟪b y, y - x⟫ with hf
  have hfm : Measurable f := (continuous_inner (𝕜 := ℝ)).measurable.comp
    (hb.prodMk (measurable_id.sub_const x))
  have hfx (y : Plane) : |f y| ≤ ‖y - x‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hb1 y))
  set F : ℕ → Plane → ℝ := fun n => (Metric.closedBall x n).indicator f with hF
  have hFm (n : ℕ) : Measurable (F n) := hfm.indicator measurableSet_closedBall
  have hFx (n : ℕ) (y : Plane) : |F n y| ≤ ‖y - x‖ :=
    (norm_indicator_le_norm_self f y).trans (hfx y)
  have hFn (n : ℕ) (y : Plane) : |F n y| ≤ n := by
    by_cases hy : y ∈ Metric.closedBall x (n : ℝ)
    · exact (hFx n y).trans (by rw [← dist_eq_norm]; exact hy)
    · simp only [hF, indicator_of_notMem hy, abs_zero]; positivity
  have hlim (y : Plane) : Tendsto (fun n => F n y) atTop (𝓝 (f y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈dist y x⌉₊] with n hn
    exact (indicator_of_mem (Metric.mem_closedBall.2 ((Nat.le_ceil _).trans
      (by exact_mod_cast hn))) f).symm
  have t1 : Tendsto (fun n => resolventMean η b r (F n) x) atTop
      (𝓝 (∫ y, f y ∂(resolventLaw η b r x))) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (hFm n).aestronglyMeasurable)
      (h1 η r b hη hr hA hb hb1 x).2.1 (fun n => .of_forall (hFx n)) (.of_forall hlim)
  have hG : Integrable fun y => ‖y - x‖ * smoothing r (x - y) := by
    refine ((h2 r hr).1.comp_sub_left x).congr (.of_forall fun y => ?_)
    simp only [norm_sub_rev]
  have hs := ((integrable_smoothing hr).comp_sub_left x).aestronglyMeasurable
  have t2 : Tendsto (fun n => conv r (F n) x) atTop
      (𝓝 (∫ y, smoothing r (x - y) * f y)) := by
    simp only [conv_eq]
    refine tendsto_integral_of_dominated_convergence _
      (fun n => hs.mul (hFm n).aestronglyMeasurable) hG (fun n => .of_forall fun y => ?_)
      (.of_forall fun y => (hlim y).const_mul _)
    rw [norm_mul, Real.norm_of_nonneg (smoothing_nonneg r _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hFx n y) (smoothing_nonneg r _)
  have t3 : Tendsto (fun n => conv r (step b r (F n)) x) atTop (𝓝 (double r b f x)) := by
    simp only [fun n => conv_step_eq hr hb hb1 (hFm n) (hFn n) (hFx n), double_def]
    exact tendsto_integral_of_dominated_convergence _
      (fun n => (measurable_integrand hb (hFm n) x).aestronglyMeasurable) (integrable_weight hr)
      (fun n => .of_forall (abs_integrand_le hb1 (hFx n)))
      (.of_forall fun q => (((hlim _).const_mul _).const_mul _).const_mul _)
  have t4 := ((t1.sub t2).add (t3.const_mul (r ^ 2 * η))).abs
  exact le_of_tendsto t4 (.of_forall fun n =>
    h η r b hη hr hA hb hb1 (F n) x n (hFm n) (hFn n) (hFx n))

end PlanarDrift.SecondOrder
