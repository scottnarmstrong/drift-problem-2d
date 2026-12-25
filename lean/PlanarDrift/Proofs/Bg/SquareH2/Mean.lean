module

public import PlanarDrift.Defs.Sobolev
import PlanarDrift.Proofs.Bg.SquareH2.Tools
import PlanarDrift.Proofs.Bg.SquareH2.Profile
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The mean value inequality for nonnegative weak supersolutions of `-Δy = 0`: at almost every
point the value is at least a constant times the integral over a disk. The averages
`∫ y(z) 2 a(1 - |z - x|²/t²) t⁻² dz` decrease in `t`, because the derivative of the kernel in `t` is
`t⁻¹ Δ s(1 - |z - x|²/t²)` with `s' = a`. For the target `Bg.GreenSquare` (§8.4). -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.SquareH2

open Spaces

variable {s a b : ℝ → ℝ}

private theorem hasFDerivAt_arg (x : Plane) (t : ℝ) (z : Plane) :
    HasFDerivAt (fun z : Plane => 1 - ‖z - x‖ ^ 2 / t ^ 2)
      (-((t ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ (z - x) : Plane →L[ℝ] ℝ))) z := by
  have h := ((((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x).norm_sq).mul_const (t ^ 2)⁻¹).const_sub 1
  simpa only [div_eq_mul_inv] using! h

private theorem fderiv_radial (hs : IsProfile s a b) (x : Plane) (t : ℝ) (z : Plane) (i : Fin 2) :
    fderiv ℝ (fun z : Plane => s (1 - ‖z - x‖ ^ 2 / t ^ 2)) z (EuclideanSpace.single i 1) =
      a (1 - ‖z - x‖ ^ 2 / t ^ 2) * (-((t ^ 2)⁻¹ * (2 * (z i - x i)))) := by
  have h : HasFDerivAt (fun z : Plane => s (1 - ‖z - x‖ ^ 2 / t ^ 2))
      (a (1 - ‖z - x‖ ^ 2 / t ^ 2) •
        -((t ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ (z - x) : Plane →L[ℝ] ℝ))) z :=
    (hs.deriv_s _).comp_hasFDerivAt z (hasFDerivAt_arg x t z)
  rw [h.fderiv]
  simp [EuclideanSpace.inner_single_right]

private theorem fderiv_fderiv_radial (hs : IsProfile s a b) (x : Plane) (t : ℝ) (z : Plane)
    (i : Fin 2) :
    fderiv ℝ (fun w => fderiv ℝ (fun z : Plane => s (1 - ‖z - x‖ ^ 2 / t ^ 2)) w
      (EuclideanSpace.single i 1)) z (EuclideanSpace.single i 1) =
      b (1 - ‖z - x‖ ^ 2 / t ^ 2) * ((t ^ 2)⁻¹ * (2 * (z i - x i))) ^ 2 -
        a (1 - ‖z - x‖ ^ 2 / t ^ 2) * ((t ^ 2)⁻¹ * 2) := by
  simp only [fderiv_radial hs]
  have h1 : HasFDerivAt (fun z : Plane => a (1 - ‖z - x‖ ^ 2 / t ^ 2))
      (b (1 - ‖z - x‖ ^ 2 / t ^ 2) •
        -((t ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ (z - x) : Plane →L[ℝ] ℝ))) z :=
    (hs.deriv_a _).comp_hasFDerivAt z (hasFDerivAt_arg x t z)
  have h2 : HasFDerivAt (fun z : Plane => -((t ^ 2)⁻¹ * (2 * (z i - x i))))
      (-((t ^ 2)⁻¹ • ((2 : ℝ) • (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)))) z :=
    ((((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.sub_const (x i)).const_mul
      2).const_mul _).neg
  rw [(h1.fun_mul h2).fderiv]
  simp [EuclideanSpace.inner_single_right]
  ring

private theorem sum_fderiv_radial (hs : IsProfile s a b) (x : Plane) {t : ℝ} (ht : 0 < t)
    (z : Plane) :
    ∑ i : Fin 2, fderiv ℝ (fun w => fderiv ℝ (fun z : Plane => s (1 - ‖z - x‖ ^ 2 / t ^ 2)) w
      (EuclideanSpace.single i 1)) z (EuclideanSpace.single i 1) =
      t * ((4 * ‖z - x‖ ^ 2 / t ^ 2 * b (1 - ‖z - x‖ ^ 2 / t ^ 2) -
        4 * a (1 - ‖z - x‖ ^ 2 / t ^ 2)) / t ^ 3) := by
  simp only [fderiv_fderiv_radial hs, Fin.sum_univ_two]
  have h : ‖z - x‖ ^ 2 = (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  generalize b (1 - ‖z - x‖ ^ 2 / t ^ 2) = B
  generalize a (1 - ‖z - x‖ ^ 2 / t ^ 2) = A
  rw [h]
  field_simp
  ring

private theorem isTest_radial (hs : IsProfile s a b) {U : Set Plane} {x : Plane} {t : ℝ}
    (ht : 0 < t) (hU : closedBall x t ⊆ U) :
    IsTest U fun z : Plane => s (1 - ‖z - x‖ ^ 2 / t ^ 2) := by
  have h : Function.support (fun z : Plane => s (1 - ‖z - x‖ ^ 2 / t ^ 2)) ⊆ closedBall x t := by
    intro z hz
    by_contra hn
    rw [mem_closedBall, dist_eq_norm, not_le] at hn
    refine hz (hs.zero _ ?_).1
    rw [sub_nonpos, one_le_div (by positivity)]
    exact pow_le_pow_left₀ ht.le hn.le 2
  exact ⟨hs.contDiff.comp (contDiff_const.sub
      (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _)),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x t) h,
    (closure_minimal h isClosed_closedBall).trans hU⟩

private theorem hasDerivAt_kernel (hs : IsProfile s a b) (N : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => 2 * a (1 - N / t ^ 2) / t ^ 2)
      ((4 * N / t ^ 2 * b (1 - N / t ^ 2) - 4 * a (1 - N / t ^ 2)) / t ^ 3) t := by
  have ht2 : t ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun t : ℝ => 1 - N / t ^ 2) (-((0 * t ^ 2 - N * (2 * t)) / (t ^ 2) ^ 2))
      t := ((hasDerivAt_const t N).div h1 ht2).const_sub 1
  have h3 := (((hs.deriv_a _).comp t h2).const_mul 2).div h1 ht2
  refine h3.congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

/-- The averages decrease. -/
private theorem average_le (hs : IsProfile s a b) {U : Set Plane} (hb : Bornology.IsBounded U)
    {y : Plane → ℝ} {r : Plane → Plane} (hy : IsH1 U y r)
    (h : ∀ φ, IsTest U φ → (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x in U, ⟪r x, ∇ φ x⟫) {x : Plane} {t T : ℝ}
    (ht : 0 < t) (htT : t ≤ T) (hT : closedBall x T ⊆ U) :
    ∫ z in U, y z * (2 * a (1 - ‖z - x‖ ^ 2 / T ^ 2) / T ^ 2) ≤
      ∫ z in U, y z * (2 * a (1 - ‖z - x‖ ^ 2 / t ^ 2) / t ^ 2) := by
  have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  have hyi : Integrable y (volume.restrict U) := hy.memLp.integrable one_le_two
  have hac : Continuous a := continuous_iff_continuousAt.2 fun u => (hs.deriv_a u).continuousAt
  have hbc := hs.continuous_b
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z ∈ U, ‖z - x‖ ^ 2 ≤ R := by
    obtain ⟨R, hR⟩ := hb.subset_closedBall x
    exact ⟨R ^ 2, fun z hz => pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [dist_eq_norm] using hR hz) 2⟩
  have hae : ∀ᵐ z ∂volume.restrict U, ‖z - x‖ ^ 2 ≤ R := by
    have h0 : ∀ᵐ z ∂volume.restrict (closure U), ‖z - x‖ ^ 2 ≤ R := by
      have hcl : IsClosed {z : Plane | ‖z - x‖ ^ 2 ≤ R} :=
        isClosed_le (by fun_prop) continuous_const
      exact (ae_restrict_iff' isClosed_closure.measurableSet).2
        (Eventually.of_forall fun z hz => closure_minimal hR hcl hz)
    exact ae_restrict_of_ae_restrict_of_subset subset_closure h0
  have hder : ∀ τ : ℝ, 0 < τ → HasDerivAt
      (fun t => ∫ z in U, y z * (2 * a (1 - ‖z - x‖ ^ 2 / t ^ 2) / t ^ 2))
      (∫ z in U, y z * ((4 * ‖z - x‖ ^ 2 / τ ^ 2 * b (1 - ‖z - x‖ ^ 2 / τ ^ 2) -
        4 * a (1 - ‖z - x‖ ^ 2 / τ ^ 2)) / τ ^ 3)) τ := by
    intro τ hτ
    have hcont : ContinuousOn (fun q : ℝ × ℝ => (4 * q.2 / q.1 ^ 2 * b (1 - q.2 / q.1 ^ 2) -
        4 * a (1 - q.2 / q.1 ^ 2)) / q.1 ^ 3) (Icc (τ / 2) (2 * τ) ×ˢ Icc 0 R) := by
      have hne : ∀ q ∈ Icc (τ / 2) (2 * τ) ×ˢ Icc 0 R, q.1 ≠ 0 := fun q hq =>
        (lt_of_lt_of_le (by linarith) hq.1.1).ne'
      have hq : ContinuousOn (fun q : ℝ × ℝ => 1 - q.2 / q.1 ^ 2)
          (Icc (τ / 2) (2 * τ) ×ˢ Icc 0 R) :=
        continuousOn_const.sub (continuousOn_snd.div (continuousOn_fst.pow 2)
          fun q h => pow_ne_zero 2 (hne q h))
      exact ((((continuousOn_const.mul continuousOn_snd).div (continuousOn_fst.pow 2)
        fun q h => pow_ne_zero 2 (hne q h)).mul (hbc.comp_continuousOn hq)).sub
        (continuousOn_const.mul (hac.comp_continuousOn hq))).div (continuousOn_fst.pow 3)
        fun q h => pow_ne_zero 3 (hne q h)
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
    have hmeas : ∀ t : ℝ, AEStronglyMeasurable
        (fun z => y z * (2 * a (1 - ‖z - x‖ ^ 2 / t ^ 2) / t ^ 2)) (volume.restrict U) := fun t =>
      hyi.aestronglyMeasurable.mul (by fun_prop : Continuous fun z : Plane =>
        2 * a (1 - ‖z - x‖ ^ 2 / t ^ 2) / t ^ 2).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (τ / 2) (2 * τ))
      (F' := fun t z => y z * ((4 * ‖z - x‖ ^ 2 / t ^ 2 * b (1 - ‖z - x‖ ^ 2 / t ^ 2) -
        4 * a (1 - ‖z - x‖ ^ 2 / t ^ 2)) / t ^ 3))
      (bound := fun z => ‖y z‖ * M) (Ioo_mem_nhds (half_lt_self hτ) (lt_two_mul_self hτ))
      (Eventually.of_forall hmeas) ?_ ?_ ?_ (hyi.norm.mul_const M) ?_).2
    · refine (hyi.norm.mul_const (2 / τ ^ 2)).mono' (hmeas τ) (Eventually.of_forall fun z => ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      obtain ⟨h1, h2⟩ := hs.slope (1 - ‖z - x‖ ^ 2 / τ ^ 2)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      linarith
    · exact hyi.aestronglyMeasurable.mul (by fun_prop : Continuous fun z : Plane =>
        (4 * ‖z - x‖ ^ 2 / τ ^ 2 * b (1 - ‖z - x‖ ^ 2 / τ ^ 2) -
          4 * a (1 - ‖z - x‖ ^ 2 / τ ^ 2)) / τ ^ 3).aestronglyMeasurable
    · filter_upwards [hae] with z hz t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (hM (t, ‖z - x‖ ^ 2) ⟨⟨ht.1.le, ht.2.le⟩, sq_nonneg _, hz⟩) (norm_nonneg _)
    · exact Eventually.of_forall fun z t ht =>
        (hasDerivAt_kernel hs _ (lt_trans (half_pos hτ) ht.1)).const_mul (y z)
  have hanti : AntitoneOn (fun t => ∫ z in U, y z * (2 * a (1 - ‖z - x‖ ^ 2 / t ^ 2) / t ^ 2))
      (Icc t T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t T)
      (fun τ hτ => (hder τ (ht.trans_le hτ.1)).continuousAt.continuousWithinAt)
      (fun τ hτ => (hder τ (ht.trans_le (interior_subset hτ).1)).hasDerivWithinAt) fun τ hτ => ?_
    have hτ' := interior_subset hτ
    have hτ0 := ht.trans_le hτ'.1
    have hθ := isTest_radial hs hτ0 ((closedBall_subset_closedBall hτ'.2).trans hT)
    have h1 := h _ hθ fun z => hs.nonneg _
    rw [integral_inner_gradient hy hθ] at h1
    simp only [sum_fderiv_radial hs x hτ0, mul_left_comm (y _) τ] at h1
    rw [integral_const_mul] at h1
    exact nonpos_of_mul_nonpos_right (by linarith) hτ0
  exact hanti ⟨le_rfl, htT⟩ ⟨htT, le_rfl⟩ htT

/-- The mean value inequality for nonnegative supersolutions, for a fixed radius. -/
theorem exists_mean_value {T : ℝ} (hT : 0 < T) : ∃ c : ℝ, 0 < c ∧
    ∀ (U : Set Plane) (y : Plane → ℝ) (r : Plane → Plane), IsOpen U → Bornology.IsBounded U →
    IsH1 U y r → (∀ φ, IsTest U φ → (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x in U, ⟪r x, ∇ φ x⟫) →
    (∀ᵐ x ∂volume.restrict U, 0 ≤ y x) →
    ∀ᵐ x ∂volume.restrict U, closedBall x T ⊆ U →
      c * ∫ z in closedBall x (T / 2), y z ≤ y x := by
  obtain ⟨s, a, b, hs⟩ := exists_isProfile
  have hac : Continuous a := continuous_iff_continuousAt.2 fun u => (hs.deriv_a u).continuousAt
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_Icc (a := (3 / 4 : ℝ)) (b := 1)).exists_isMinOn
    ⟨1, by norm_num, le_rfl⟩ hac.continuousOn
  have ha0 : 0 < a u₀ := (hs.pos u₀ (by linarith [hu₀.1])).2
  refine ⟨a u₀ / (Real.pi * T ^ 2), by positivity, fun U y r hU hb hy h hy0 => ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  have hyi : Integrable y (volume.restrict U) := hy.memLp.integrable one_le_two
  have hli : LocallyIntegrable (U.indicator y) volume :=
    ((integrable_indicator_iff hU.measurableSet).2 hyi).locallyIntegrable
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average volume hli 1
  filter_upwards [ae_restrict_of_ae hleb, ae_restrict_mem hU.measurableSet] with x hx hxU hball
  have hker : ∀ t : ℝ, Continuous fun z : Plane => 2 * a (1 - ‖z - x‖ ^ 2 / t ^ 2) / t ^ 2 :=
    fun t => by fun_prop
  have hint : ∀ t : ℝ, Integrable (fun z => y z * (2 * a (1 - ‖z - x‖ ^ 2 / t ^ 2) / t ^ 2))
      (volume.restrict U) := fun t => by
    refine (hyi.norm.mul_const (2 / t ^ 2)).mono'
      (hyi.aestronglyMeasurable.mul (hker t).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    obtain ⟨h1, h2⟩ := hs.slope (1 - ‖z - x‖ ^ 2 / t ^ 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    linarith
  -- the average over a small disk is an upper bound
  have hup : ∀ t : ℝ, 0 < t → t ≤ T →
      ∫ z in U, y z * (2 * a (1 - ‖z - x‖ ^ 2 / T ^ 2) / T ^ 2) ≤
        2 * Real.pi * ⨍ z in closedBall x t, U.indicator y z := by
    intro t ht htT
    refine (average_le hs hb hy h ht htT hball).trans ?_
    have hsub : closedBall x t ⊆ U := (closedBall_subset_closedBall htT).trans hball
    have hvol : volume.real (closedBall x t) = t ^ 2 * Real.pi := by
      rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two]
      simp [ht.le, Real.pi_pos.le]
    have e1 : ∫ z in closedBall x t, U.indicator y z = ∫ z in closedBall x t, y z :=
      setIntegral_congr_fun isClosed_closedBall.measurableSet
        fun z hz => indicator_of_mem (hsub hz) y
    have e2 : ∫ z in closedBall x t, y z = ∫ z in U, (closedBall x t).indicator y z := by
      rw [setIntegral_indicator isClosed_closedBall.measurableSet,
        inter_eq_self_of_subset_right hsub]
    rw [setAverage_eq, hvol, e1, e2, smul_eq_mul, ← mul_assoc, ← integral_const_mul]
    refine integral_mono_ae (hint t)
      ((hyi.indicator isClosed_closedBall.measurableSet).const_mul _) ?_
    filter_upwards [hy0] with z hz
    by_cases hzB : z ∈ closedBall x t
    · rw [indicator_of_mem hzB, mul_comm (y z)]
      refine mul_le_mul_of_nonneg_right ?_ hz
      have h2 := (hs.slope (1 - ‖z - x‖ ^ 2 / t ^ 2)).2
      have hpi := Real.pi_pos
      calc 2 * a (1 - ‖z - x‖ ^ 2 / t ^ 2) / t ^ 2 ≤ 2 * 1 / t ^ 2 := by gcongr
        _ = 2 * Real.pi * (t ^ 2 * Real.pi)⁻¹ := by field_simp
    · rw [indicator_of_notMem hzB, mul_zero]
      rw [mem_closedBall, dist_eq_norm, not_le] at hzB
      have h3 : 1 - ‖z - x‖ ^ 2 / t ^ 2 ≤ 0 := by
        rw [sub_nonpos, one_le_div (by positivity)]
        exact pow_le_pow_left₀ ht.le hzB.le 2
      rw [(hs.zero _ h3).2.1]
      simp
  have hlim := (hx (ι := ℝ) (l := 𝓝[>] 0) (fun _ => x) id tendsto_id
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact mem_closedBall_self (by simpa using ht.le))).const_mul (2 * Real.pi)
  have h4 := ge_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT hT] with t ht
    exact hup t ht.1 ht.2)
  rw [indicator_of_mem hxU] at h4
  -- the lower bound
  have hsub : closedBall x (T / 2) ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hball
  have h5 : 2 * a u₀ / T ^ 2 * ∫ z in closedBall x (T / 2), y z ≤
      ∫ z in U, y z * (2 * a (1 - ‖z - x‖ ^ 2 / T ^ 2) / T ^ 2) := by
    have e2 : ∫ z in closedBall x (T / 2), y z =
        ∫ z in U, (closedBall x (T / 2)).indicator y z := by
      rw [setIntegral_indicator isClosed_closedBall.measurableSet,
        inter_eq_self_of_subset_right hsub]
    rw [e2, ← integral_const_mul]
    refine integral_mono_ae ((hyi.indicator isClosed_closedBall.measurableSet).const_mul _)
      (hint T) ?_
    filter_upwards [hy0] with z hz
    by_cases hzB : z ∈ closedBall x (T / 2)
    · rw [indicator_of_mem hzB, mul_comm (y z)]
      refine mul_le_mul_of_nonneg_right ?_ hz
      rw [mem_closedBall, dist_eq_norm] at hzB
      have h6 : ‖z - x‖ ^ 2 / T ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have := pow_le_pow_left₀ (norm_nonneg _) hzB 2
        linarith
      have h7 : a u₀ ≤ a (1 - ‖z - x‖ ^ 2 / T ^ 2) :=
        hmin ⟨by linarith, by linarith [show 0 ≤ ‖z - x‖ ^ 2 / T ^ 2 by positivity]⟩
      gcongr
    · rw [indicator_of_notMem hzB, mul_zero]
      have := (hs.slope (1 - ‖z - x‖ ^ 2 / T ^ 2)).1
      positivity
  have h8 := h5.trans h4
  have hpi := Real.pi_pos
  calc a u₀ / (Real.pi * T ^ 2) * ∫ z in closedBall x (T / 2), y z
      = (2 * Real.pi)⁻¹ * (2 * a u₀ / T ^ 2 * ∫ z in closedBall x (T / 2), y z) := by
        field_simp
    _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * y x) := by gcongr
    _ = y x := by field_simp

end PlanarDrift.SquareH2
