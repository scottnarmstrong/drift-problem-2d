module

public import PlanarDrift.Proofs.Bg.Harmonic.Kernel

/-! Section 8, tools for `Good.Ring` (§8.5). A function which is within `ε` of a harmonic
function in every ball of radius `2t` is within `Cε` of its mollification at the scale `t`, whose
Laplacian is at most `Cε`: the mollification reproduces harmonic functions. This replaces the
compactness argument of the paper and the gluing of the local harmonic functions. -/

public section

open MeasureTheory Set Filter Topology
open scoped Laplacian

namespace PlanarDrift.RatiosB

open Harmonic

/-- The radial kernel of radius `t` with integral one. -/
@[expose] noncomputable def molli (t : ℝ) (x : Plane) : ℝ := (mass 0 t)⁻¹ * Harmonic.ker t x

variable {t : ℝ}

theorem mass_pos (ht : 0 < t) : 0 < mass 0 t :=
  lt_of_lt_of_le (by have := integral_ker_one_pos; positivity) (le_mass ht (by simp))

theorem contDiff_molli (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (molli t) :=
  contDiff_const.mul (contDiff_ker t)

theorem molli_nonneg (ht : 0 < t) (x : Plane) : 0 ≤ molli t x :=
  mul_nonneg (inv_nonneg.2 (mass_pos ht).le) (profile_nonneg _ _)

theorem molli_eq_zero (ht : 0 < t) {x : Plane} (hx : t < ‖x‖) : molli t x = 0 := by
  rw [molli, Harmonic.ker, profile_eq_zero ht hx.le, mul_zero]

theorem hasCompactSupport_molli (ht : 0 < t) : HasCompactSupport (molli t) :=
  (hasCompactSupport_ker ht).mul_left

/-- The mollification reproduces harmonic functions. -/
theorem conv_molli (ht : 0 < t) {U : Set Plane} (hU : IsOpen U) {g : Plane → ℝ}
    (hg : ContDiffOn ℝ 2 g U) (hΔ : ∀ x ∈ U, Δ g x = 0) {x : Plane}
    (hx : Metric.closedBall x t ⊆ U) : conv (molli t) g x = g x := by
  have h := conv_ker (μ := 0) ht hU hg (fun x hx => by rw [hΔ x hx, zero_mul]) hx
  have e : conv (molli t) g x = (mass 0 t)⁻¹ * conv (Harmonic.ker t) g x := by
    rw [conv, conv, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [molli, smul_eq_mul]
    ring
  rw [e, h, mul_comm (g x), inv_mul_cancel_left₀ (mass_pos ht).ne']

theorem integral_molli (ht : 0 < t) : ∫ x, molli t x = 1 := by
  have h := conv_molli ht isOpen_univ (g := fun _ => 1) contDiffOn_const
    (fun x _ => by rw [InnerProductSpace.laplacian_const]; rfl) (x := 0) (subset_univ _)
  simp only [conv, one_smul, zero_sub] at h
  rwa [integral_neg_eq_self] at h

theorem continuous_laplacian_molli (t : ℝ) : Continuous (Δ (molli t)) := by
  have h2 : ContDiff ℝ 1 (fderiv ℝ (molli t)) :=
    (contDiff_infty.1 (contDiff_molli t) 2).fderiv_right (by norm_num)
  have h3 := h2.continuous_fderiv (by norm_num)
  rw [funext (Basic.laplacian_eq_sum (molli t))]
  fun_prop

theorem laplacian_molli_eq_zero (ht : 0 < t) {x : Plane} (hx : t < ‖x‖) : Δ (molli t) x = 0 := by
  have h : molli t =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact molli_eq_zero ht hy
  rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds, InnerProductSpace.laplacian_const]
  rfl

/-- Convolutions of two functions which are close to each other near the point. -/
theorem abs_conv_sub_le {K F G : Plane → ℝ} (hK : Continuous K)
    (hK0 : ∀ z, t < ‖z‖ → K z = 0) (hF : LocallyIntegrable F) (hG : LocallyIntegrable G) {ε : ℝ}
    {x : Plane} (h : ∀ y ∈ Metric.closedBall x t, |F y - G y| ≤ ε) :
    |conv K F x - conv K G x| ≤ ε * ∫ z, |K z| := by
  have hc : HasCompactSupport K := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) t) fun z hz => hK0 z ?_
    simpa using hz
  have e : ∫ z, |K z| = ∫ y, |K (x - y)| :=
    (integral_sub_left_eq_self (fun z => |K z|) volume x).symm
  have hi : Integrable fun y => |K (x - y)| :=
    ((hK.integrable_of_hasCompactSupport hc).comp_sub_left x).abs
  rw [conv, conv, ← integral_sub (integrable_conv hc hK hF x) (integrable_conv hc hK hG x), e,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul ε) (.of_forall fun y => ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_or_gt ‖x - y‖ t with hy | hy
  · exact mul_le_mul_of_nonneg_right
      (h y (by rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm])) (abs_nonneg _)
  · rw [hK0 _ hy, abs_zero, mul_zero, mul_zero]

theorem locallyIntegrable_indicator {W : Set Plane} (hW : MeasurableSet W) {f : Plane → ℝ} {M : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict W)) (hM : ∀ x ∈ W, |f x| ≤ M) :
    LocallyIntegrable (W.indicator f) := by
  refine (locallyIntegrable_const (max M 0)).mono
    ((aestronglyMeasurable_indicator_iff hW).2 hf) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (le_max_right M 0)]
  by_cases hx : x ∈ W
  · rw [indicator_of_mem hx]; exact (hM x hx).trans (le_max_left _ _)
  · rw [indicator_of_notMem hx, norm_zero]; exact le_max_right _ _

/-- The smooth function `h` near a function which is locally almost harmonic. -/
theorem exists_almost_harmonic (ht : 0 < t) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (V W : Set Plane) (f : Plane → ℝ)
    (ε M : ℝ), MeasurableSet W → AEStronglyMeasurable f (volume.restrict W) →
    (∀ x ∈ W, 0 ≤ f x ∧ f x ≤ M) →
    (∀ x ∈ V, ∃ (U : Set Plane) (g : Plane → ℝ), IsOpen U ∧ Metric.ball x (2 * t) ⊆ U ∧ U ⊆ W ∧
      ContDiffOn ℝ 2 g U ∧ (∀ y ∈ U, Δ g y = 0) ∧ ∀ y ∈ U, |f y - g y| ≤ ε) →
    ∃ h : Plane → ℝ, ContDiff ℝ 2 h ∧ (∀ x, 0 ≤ h x) ∧
      ∀ x ∈ V, |h x - f x| ≤ C * ε ∧ |Δ h x| ≤ C * ε := by
  set I := ∫ z, |Δ (molli t) z| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun z => abs_nonneg _
  refine ⟨2 + I, by positivity, fun V W f ε M hW hf hM hloc => ?_⟩
  have hM' : ∀ x ∈ W, |f x| ≤ M := fun x hx => by rw [abs_of_nonneg (hM x hx).1]; exact (hM x hx).2
  have hF := locallyIntegrable_indicator hW hf hM'
  have hc := hasCompactSupport_molli ht
  have hk : ContDiff ℝ 2 (molli t) := contDiff_infty.1 (contDiff_molli t) 2
  refine ⟨conv (molli t) (W.indicator f), contDiff_conv (n := 2) hc hk hF, fun x => ?_,
    fun x hx => ?_⟩
  · refine integral_nonneg fun y => mul_nonneg ?_ (molli_nonneg ht _)
    exact indicator_nonneg (fun y hy => (hM y hy).1) y
  obtain ⟨U, g, hU, hxU, hUW, hg, hΔ, hfg⟩ := hloc x hx
  have hxx : x ∈ U := hxU (Metric.mem_ball_self (by positivity))
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hfg x hxx)
  have hG : LocallyIntegrable (U.indicator g) := by
    refine locallyIntegrable_indicator (M := M + ε) hU.measurableSet
      (hg.continuousOn.aestronglyMeasurable hU.measurableSet) fun y hy => ?_
    have h1 := abs_le.1 (hfg y hy)
    have h2 := abs_le.1 (hM' y (hUW hy))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hball : ∀ y ∈ Metric.ball x t, Metric.closedBall y t ⊆ U := fun y hy z hz => by
    refine hxU (Metric.mem_ball.2 ((dist_triangle z y x).trans_lt ?_))
    linarith [Metric.mem_ball.1 hy, Metric.mem_closedBall.1 hz]
  have hrep : ∀ y ∈ Metric.ball x t, conv (molli t) (U.indicator g) y = g y := fun y hy => by
    rw [← conv_molli ht hU hg hΔ (hball y hy)]
    refine integral_congr_ae (.of_forall fun s => ?_)
    by_cases hs : s ∈ U
    · simp only [indicator_of_mem hs]
    · have : t < ‖y - s‖ := by
        by_contra! h
        exact hs (hball y hy (by rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm]))
      simp only [molli_eq_zero ht this, smul_zero]
  have hx0 := Metric.mem_ball_self (x := x) ht
  have hdiff : ∀ y ∈ Metric.closedBall x t, |W.indicator f y - U.indicator g y| ≤ ε :=
    fun y hy => by
      have hy' := hball x hx0 hy
      rw [indicator_of_mem hy', indicator_of_mem (hUW hy')]
      exact hfg y hy'
  constructor
  · have h1 := abs_conv_sub_le hk.continuous (fun z hz => molli_eq_zero ht hz) hF hG hdiff
    rw [hrep x hx0] at h1
    have e : ∫ z, |molli t z| = 1 := by
      simp only [abs_of_nonneg (molli_nonneg ht _), integral_molli ht]
    rw [e, mul_one] at h1
    have h2 := abs_sub_le (conv (molli t) (W.indicator f) x) (g x) (f x)
    have h3 := hfg x hxx
    rw [abs_sub_comm] at h3
    nlinarith
  · have h1 := abs_conv_sub_le (continuous_laplacian_molli t)
      (fun z hz => laplacian_molli_eq_zero ht hz) hF hG hdiff
    have h2 : Δ (conv (molli t) (U.indicator g)) x = 0 := by
      have : conv (molli t) (U.indicator g) =ᶠ[𝓝 x] g :=
        eventually_of_mem (Metric.ball_mem_nhds x ht) hrep
      rw [(InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds, hΔ x hxx]
    rw [← laplacian_conv hc hk hF, ← laplacian_conv hc hk hG, h2, sub_zero] at h1
    nlinarith

end PlanarDrift.RatiosB
