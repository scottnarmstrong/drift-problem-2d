module

public import PlanarDrift.Proofs.Bg.Harmonic.Glue
public import PlanarDrift.Proofs.Bg.Harmonic.Kernel
public import Mathlib.MeasureTheory.Function.L2Space

/-! `Bg.InteriorDerivatives` (§6.5). A weak solution of `Δu = μu` is mollified; the mollified
functions are reproduced by the radial kernel of radius `ρ`, by `Bg.CircleMean`. In the limit `u`
is almost everywhere the convolution of the kernel with `u`, divided by a constant. This function is
smooth, and its derivatives are bounded by those of the kernel. -/

public section

open MeasureTheory Set Filter Topology
open scoped Laplacian

namespace PlanarDrift.Harmonic

variable {U : Set Plane} {μ ρ : ℝ} {u : Plane → ℝ}

/-- A weak solution is reproduced by the kernel. -/
theorem ae_eq_conv_ker (hU : IsOpen U) (hu : LocallyIntegrable (U.indicator u))
    (h : ∀ φ, IsTest U φ → ∫ x in U, u x * (Δ φ x - μ * φ x) = 0) (hρ : 0 < ρ) :
    ∀ᵐ y : Plane, Metric.closedBall y (3 * ρ) ⊆ U →
      U.indicator u y * mass μ ρ = conv (ker ρ) (U.indicator u) y := by
  set g := U.indicator u with hg
  let η : ℕ → ContDiffBump (0 : Plane) := fun k =>
    ⟨ρ / (k + 1) / 2, ρ / (k + 1), by positivity, half_lt_self (by positivity)⟩
  have hη : Tendsto (fun k => (η k).rOut) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat ρ |>.comp (tendsto_add_atTop_nat 1) |>.congr fun k => by
      simp [η]
  have hηρ : ∀ k, (η k).rOut ≤ ρ := fun k => div_le_self hρ.le (by simp)
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (K := 2) hη (.of_forall fun k => by simp only [η]; linarith) hu
  filter_upwards [hlim] with y hy hyU
  simp only [← conv_eq_lsmul] at hy
  have hsm : ∀ k, ContDiff ℝ (⊤ : ℕ∞) ((η k).normed (volume : Measure Plane)) := fun k =>
    (η k).contDiff_normed
  have hcs : ∀ k, HasCompactSupport ((η k).normed (volume : Measure Plane)) := fun k =>
    (η k).hasCompactSupport_normed
  have hkc : Continuous (conv (ker ρ) g) :=
    (contDiff_conv (hasCompactSupport_ker hρ) (contDiff_ker ρ) hu).continuous
  have hlim2 := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hη hkc y
  simp only [← conv_eq_lsmul] at hlim2
  refine tendsto_nhds_unique (hy.mul_const (mass μ ρ)) (hlim2.congr fun k => ?_)
  rw [conv_conv_comm (hcs k) (hsm k).continuous (hasCompactSupport_ker hρ)
    (contDiff_ker ρ).continuous hu]
  refine conv_ker (V := Metric.ball y (2 * ρ)) hρ Metric.isOpen_ball
    ((contDiff_infty.1 (contDiff_conv (hcs k) (hsm k) hu) 2).contDiffOn) (fun x hx => ?_)
    (Metric.closedBall_subset_ball (by linarith))
  refine laplacian_conv_of_weak hU hu h (hsm k) (ρ := (η k).rOut)
    (η k).tsupport_normed_eq.le fun z hz => hyU ?_
  rw [Metric.mem_closedBall] at hz ⊢
  have h1 := Metric.mem_ball.1 hx
  have h2 := hηρ k
  linarith [dist_triangle z x y]

/-- The smooth version, locally. -/
@[expose] noncomputable def smoothVersion (U : Set Plane) (u : Plane → ℝ) (μ ρ : ℝ) (x : Plane) :
    ℝ := (mass μ ρ)⁻¹ • conv (ker ρ) (U.indicator u) x

theorem contDiff_smoothVersion (hu : LocallyIntegrable (U.indicator u)) (hρ : 0 < ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothVersion U u μ ρ) :=
  (contDiff_conv (hasCompactSupport_ker hρ) (contDiff_ker ρ) hu).const_smul _

theorem mass_pos (hρ : 0 < ρ) (hμ : |μ| * ρ ^ 2 ≤ 1) : 0 < mass μ ρ := by
  have := integral_ker_one_pos
  exact lt_of_lt_of_le (by positivity) (le_mass hρ hμ)

theorem smoothVersion_ae_eq (hU : IsOpen U) (hu : LocallyIntegrable (U.indicator u))
    (h : ∀ φ, IsTest U φ → ∫ x in U, u x * (Δ φ x - μ * φ x) = 0) (hρ : 0 < ρ)
    (hμ : |μ| * ρ ^ 2 ≤ 1) {x : Plane} (hx : Metric.closedBall x (4 * ρ) ⊆ U) :
    smoothVersion U u μ ρ =ᵐ[volume.restrict (Metric.ball x ρ)] u := by
  filter_upwards [ae_restrict_of_ae (ae_eq_conv_ker hU hu h hρ),
    ae_restrict_mem measurableSet_ball] with y hy hyx
  have hyx' := Metric.mem_ball.1 hyx
  have h1 : Metric.closedBall y (3 * ρ) ⊆ U := fun z hz => hx <| by
    rw [Metric.mem_closedBall] at hz ⊢
    linarith [dist_triangle z y x]
  have h2 : y ∈ U := h1 (Metric.mem_closedBall_self (by positivity))
  have h3 := hy h1
  rw [smoothVersion, ← h3, indicator_of_mem h2, smul_eq_mul, mul_comm (u y),
    inv_mul_cancel_left₀ (mass_pos hρ hμ).ne']

theorem laplacian_smoothVersion (hU : IsOpen U) (hu : LocallyIntegrable (U.indicator u))
    (h : ∀ φ, IsTest U φ → ∫ x in U, u x * (Δ φ x - μ * φ x) = 0) (hρ : 0 < ρ)
    {x : Plane} (hx : Metric.closedBall x ρ ⊆ U) :
    Δ (smoothVersion U u μ ρ) x = μ * smoothVersion U u μ ρ x := by
  have h1 := InnerProductSpace.laplacian_smul (𝕜 := ℝ) (mass μ ρ)⁻¹ (x := x) (contDiff_infty.1
    (contDiff_conv (hasCompactSupport_ker hρ) (contDiff_ker ρ) hu) 2).contDiffAt
  refine h1.trans ?_
  rw [laplacian_conv_of_weak hU hu h (contDiff_ker ρ) (tsupport_ker hρ) hx, smoothVersion,
    smul_eq_mul, smul_eq_mul]
  ring

theorem norm_iteratedFDeriv_ker (n : ℕ) (hρ : 0 < ρ) (x : Plane) :
    ‖iteratedFDeriv ℝ n (ker ρ) x‖ = ρ⁻¹ ^ n * ‖iteratedFDeriv ℝ n (ker 1) (ρ⁻¹ • x)‖ := by
  have h1 := congrFun (iteratedFDeriv_comp_const_smul ρ⁻¹ (contDiff_infty.1 (contDiff_ker 1) n)) x
  rw [funext (ker_eq ρ), h1, norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg hρ.le]

/-- The Cauchy–Schwarz inequality on a ball. -/
private theorem setIntegral_abs_le {B : Set Plane} (hB : volume B ≠ ⊤) {f : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict B)) :
    ∫ x in B, |f x| ≤ √(volume.real B) * √(∫ x in B, f x ^ 2) := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hB
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict B) (p := 2) (q := 2)
    (Real.HolderConjugate.two_two) (f := fun _ => (1 : ℝ)) (g := fun x => |f x|)
    (.of_forall fun _ => zero_le_one) (.of_forall fun x => abs_nonneg _)
    (memLp_const _) (h2.symm ▸ hf.abs)
  simpa [Real.sqrt_eq_rpow, sq_abs] using h

/-- The derivatives of the smooth version. -/
theorem exists_bound_smoothVersion (n : ℕ) : ∃ E : ℝ, 0 ≤ E ∧ ∀ (U : Set Plane) (u : Plane → ℝ)
    (μ ρ : ℝ) (x : Plane), MemLp (U.indicator u) 2 → 0 < ρ → |μ| * ρ ^ 2 ≤ 1 →
      Metric.closedBall x ρ ⊆ U → ‖iteratedFDeriv ℝ n (smoothVersion U u μ ρ) x‖ ≤
        E / ρ ^ (n + 1) * √(∫ y in Metric.closedBall x ρ, u y ^ 2) := by
  have hc : HasCompactSupport (iteratedFDeriv ℝ n (ker 1)) :=
    (hasCompactSupport_ker one_pos).iteratedFDeriv n
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuous
    ((contDiff_infty.1 (contDiff_ker 1) n).continuous_iteratedFDeriv le_rfl)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hm := integral_ker_one_pos
  set m := ∫ x, ker 1 x with hmdef
  refine ⟨2 / m * D * √Real.pi, by positivity, fun U u μ ρ x hu hρ hμ hx => ?_⟩
  have hul : LocallyIntegrable (U.indicator u) := hu.locallyIntegrable one_le_two
  have hM := mass_pos hρ hμ
  have hsm := contDiff_conv (hasCompactSupport_ker hρ) (contDiff_ker ρ) hul
  have hB : MeasurableSet (Metric.closedBall x ρ) := Metric.isClosed_closedBall.measurableSet
  have hBf : volume (Metric.closedBall x ρ) ≠ ⊤ := (isCompact_closedBall x ρ).measure_ne_top
  have huB : MemLp u 2 (volume.restrict (Metric.closedBall x ρ)) := by
    refine (memLp_congr_ae ?_).1 (hu.restrict (Metric.closedBall x ρ))
    filter_upwards [ae_restrict_mem hB] with y hy using indicator_of_mem (hx hy) u
  have hvol : √(volume.real (Metric.closedBall x ρ)) = √Real.pi * ρ := by
    rw [Measure.real, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le, mul_comm]
    simp [Real.pi_pos.le, Real.sqrt_mul, Real.sqrt_sq hρ.le]
  have h1 : ‖iteratedFDeriv ℝ n (conv (ker ρ) (U.indicator u)) x‖ ≤
      D * ρ⁻¹ ^ n * (√Real.pi * ρ * √(∫ y in Metric.closedBall x ρ, u y ^ 2)) := by
    refine (norm_iteratedFDeriv_conv_le (hasCompactSupport_ker hρ) (contDiff_ker ρ) hul n x).trans
      ?_
    rw [← hvol]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_abs_le hBf huB) (by positivity))
    rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Metric.closedBall x ρ) fun t ht => ?_]
    · have : IsFiniteMeasure (volume.restrict (Metric.closedBall x ρ)) :=
        isFiniteMeasure_restrict.2 hBf
      refine integral_mono_of_nonneg (.of_forall fun t => by positivity)
        ((huB.integrable one_le_two).abs.const_mul _) ?_
      filter_upwards [ae_restrict_mem hB] with t ht
      rw [indicator_of_mem (hx ht), norm_iteratedFDeriv_ker n hρ, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hD _) (by positivity)
    · have : iteratedFDeriv ℝ n (ker ρ) (x - t) = 0 := by
        by_contra hne
        refine ht ?_
        have h2 := tsupport_ker hρ (support_iteratedFDeriv_subset n hne)
        rwa [mem_closedBall_zero_iff, ← dist_eq_norm, dist_comm] at h2
      rw [this, norm_zero, mul_zero]
  have h2 : iteratedFDeriv ℝ n (smoothVersion U u μ ρ) x =
      (mass μ ρ)⁻¹ • iteratedFDeriv ℝ n (conv (ker ρ) (U.indicator u)) x :=
    iteratedFDeriv_const_smul_apply' (contDiff_infty.1 hsm n).contDiffAt
  rw [h2, norm_smul, norm_inv, Real.norm_of_nonneg hM.le]
  have h3 : (mass μ ρ)⁻¹ ≤ (ρ ^ 2 * m / 2)⁻¹ := inv_anti₀ (by positivity) (le_mass hρ hμ)
  refine (mul_le_mul h3 h1 (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [inv_pow, pow_succ ρ n]
  field_simp

end PlanarDrift.Harmonic

namespace PlanarDrift

open Harmonic

/-- Interior regularity for `Δu = μu`, §6.5. -/
theorem Bg.InteriorDerivatives.proof : Bg.InteriorDerivatives.Stmt := by
  intro A
  choose E hE0 hE using exists_bound_smoothVersion
  set a : ℝ := 4 * (1 + |A|) with ha
  have ha4 : 4 ≤ a := by have := abs_nonneg A; linarith
  have ha0 : 0 < a := by linarith
  refine ⟨fun n => E n * (2 * a) ^ (n + 1), fun U μ u hU hu h => ?_⟩
  have hu2 : MemLp (U.indicator u) 2 := (memLp_indicator_iff_restrict hU.measurableSet).2 hu
  have hul : LocallyIntegrable (U.indicator u) := hu2.locallyIntegrable one_le_two
  have hloc : ∀ x ∈ U, ∃ ρ, 0 < ρ ∧ |μ| * ρ ^ 2 ≤ 1 ∧ Metric.closedBall x (4 * ρ) ⊆ U := by
    intro x hx
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
    have hμ := abs_nonneg μ
    refine ⟨min (r / 4) (1 / (1 + |μ|)), lt_min (by positivity) (by positivity), ?_,
      (Metric.closedBall_subset_closedBall ?_).trans hrU⟩
    · have h1 : min (r / 4) (1 / (1 + |μ|)) ^ 2 ≤ (1 / (1 + |μ|)) ^ 2 :=
        pow_le_pow_left₀ (le_min (by positivity) (by positivity)) (min_le_right _ _) 2
      refine (mul_le_mul_of_nonneg_left h1 hμ).trans ?_
      rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
      nlinarith
    · linarith [min_le_left (r / 4) (1 / (1 + |μ|))]
  obtain ⟨v, hv, hvu⟩ := exists_contDiffOn_of_local (U := U) (u := u) fun x hx => by
    obtain ⟨ρ, hρ, hμ, hxU⟩ := hloc x hx
    exact ⟨Metric.ball x ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ,
      (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith))).trans hxU,
      smoothVersion U u μ ρ, contDiff_smoothVersion hul hρ, smoothVersion_ae_eq hU hul h hρ hμ hxU⟩
  have hev : ∀ (x : Plane) (ρ : ℝ), 0 < ρ → |μ| * ρ ^ 2 ≤ 1 → Metric.closedBall x (4 * ρ) ⊆ U →
      v =ᶠ[𝓝 x] smoothVersion U u μ ρ := by
    intro x ρ hρ hμ hxU
    have hsub : Metric.ball x ρ ⊆ U := (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))).trans hxU
    have hvu' : v =ᵐ[volume.restrict (Metric.ball x ρ)] u :=
      ae_restrict_of_ae_restrict_of_subset hsub hvu
    have hae := hvu'.trans (smoothVersion_ae_eq hU hul h hρ hμ hxU).symm
    exact eventually_of_mem (Metric.ball_mem_nhds x hρ) (Measure.eqOn_open_of_ae_eq
      (μ := volume) hae Metric.isOpen_ball (hv.continuousOn.mono hsub)
      (contDiff_smoothVersion hul hρ).continuous.continuousOn)
  refine ⟨v, hv, hvu, fun x hx => ?_, fun n x t ht hxt hμt => ?_⟩
  · obtain ⟨ρ, hρ, hμ, hxU⟩ := hloc x hx
    have h1 := hev x ρ hρ hμ hxU
    rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds, h1.eq_of_nhds]
    exact laplacian_smoothVersion hU hul h hρ
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hxU)
  · set ρ : ℝ := t / (2 * a) with hρdef
    have hρ : 0 < ρ := by positivity
    have hta : t = ρ * (2 * a) := by rw [hρdef]; field_simp
    have hρt : 8 * ρ ≤ t := by rw [hta]; nlinarith
    have hμ : |μ| * ρ ^ 2 ≤ 1 := by
      have h1 : |μ| * ρ ^ 2 * (4 * a ^ 2) ≤ A := by
        refine le_trans (le_of_eq ?_) hμt
        rw [hta]; ring
      have h2 : A ≤ 4 * a ^ 2 := by nlinarith [le_abs_self A, abs_nonneg A]
      by_contra hcon
      have h3 : 0 < (|μ| * ρ ^ 2 - 1) * (4 * a ^ 2) := by
        have := not_le.1 hcon
        exact mul_pos (by linarith) (by positivity)
      linarith
    have hsub : Metric.closedBall x (4 * ρ) ⊆ Metric.ball x t :=
      Metric.closedBall_subset_ball (by linarith)
    have hsub1 : Metric.closedBall x ρ ⊆ Metric.ball x t :=
      Metric.closedBall_subset_ball (by linarith)
    rw [((hev x ρ hρ hμ (hsub.trans hxt)).iteratedFDeriv ℝ n).eq_of_nhds]
    refine (hE n U u μ ρ x hu2 hρ hμ (hsub1.trans hxt)).trans ?_
    have hi : IntegrableOn (fun y => u y ^ 2) (Metric.ball x t) :=
      (hu.mono_measure (Measure.restrict_mono hxt le_rfl)).integrable_sq
    have h1 : ∫ y in Metric.closedBall x ρ, u y ^ 2 ≤ ∫ y in Metric.ball x t, u y ^ 2 :=
      setIntegral_mono_set hi (.of_forall fun y => sq_nonneg _) (.of_forall hsub1)
    have h2 : E n / ρ ^ (n + 1) = E n * (2 * a) ^ (n + 1) / t ^ (n + 1) := by
      rw [hta, mul_pow ρ (2 * a)]
      field_simp
    rw [h2]
    have := hE0 n
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (by positivity)

end PlanarDrift
