module

public import PlanarDrift.Proofs.Bg.Harmonic.CircleMean
public import PlanarDrift.Proofs.Bg.Harmonic.Conv

/-! The radial smooth kernel of radius `ρ` reproduces the solutions of `Δv = μv`, up to a factor
which is at least `cρ²` if `|μ|ρ² ≤ 1`. For `Bg.InteriorDerivatives` (§6.5). -/

public section

open MeasureTheory Set Filter Topology
open scoped Laplacian

namespace PlanarDrift.Harmonic

/-- The profile of the kernel. -/
@[expose] noncomputable def profile (ρ s : ℝ) : ℝ := Real.smoothTransition (1 - 2 * (s / ρ) ^ 2)

/-- The kernel of radius `ρ`. -/
@[expose] noncomputable def ker (ρ : ℝ) (x : Plane) : ℝ := profile ρ ‖x‖

theorem profile_nonneg (ρ s : ℝ) : 0 ≤ profile ρ s := Real.smoothTransition.nonneg _

theorem profile_eq_zero {ρ s : ℝ} (hρ : 0 < ρ) (hs : ρ ≤ s) : profile ρ s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 1 ≤ s / ρ := (one_le_div hρ).2 hs
  nlinarith

theorem ker_eq (ρ : ℝ) (x : Plane) : ker ρ x = ker 1 (ρ⁻¹ • x) := by
  simp only [ker, profile, norm_smul, norm_inv, Real.norm_eq_abs, div_one, mul_pow, inv_pow, sq_abs,
    div_pow]
  congr 3; ring

theorem contDiff_ker (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ker ρ) := by
  have h : ker ρ = fun x => Real.smoothTransition (1 - 2 * (‖x‖ ^ 2 / ρ ^ 2)) := by
    funext x; rw [ker, profile, div_pow]
  rw [h]
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_norm_sq ℝ).div_const _)))

theorem tsupport_ker {ρ : ℝ} (hρ : 0 < ρ) : tsupport (ker ρ) ⊆ Metric.closedBall 0 ρ := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hx (profile_eq_zero hρ (not_le.1 h).le)

theorem hasCompactSupport_ker {ρ : ℝ} (hρ : 0 < ρ) : HasCompactSupport (ker ρ) :=
  (isCompact_closedBall 0 ρ).of_isClosed_subset (isClosed_tsupport _) (tsupport_ker hρ)

theorem integrable_ker {ρ : ℝ} (hρ : 0 < ρ) : Integrable (ker ρ) :=
  (contDiff_ker ρ).continuous.integrable_of_hasCompactSupport (hasCompactSupport_ker hρ)

theorem integral_ker_one_pos : 0 < ∫ x, ker 1 x := by
  refine (contDiff_ker 1).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hasCompactSupport_ker one_pos) (fun x => profile_nonneg _ _) (x := 0) ?_
  simp [ker, profile]

theorem integral_ker {ρ : ℝ} (hρ : 0 < ρ) : ∫ x, ker ρ x = ρ ^ 2 * ∫ x, ker 1 x := by
  rw [funext (ker_eq ρ), Measure.integral_comp_inv_smul]
  simp [abs_of_pos (pow_pos hρ 2)]

/-- The factor. -/
@[expose] noncomputable def mass (μ ρ : ℝ) : ℝ :=
  ∫ x : Plane, ker ρ x * ∑' n, besselTerm μ ‖x‖ n

private theorem half_le_bessel {μ ρ s : ℝ} (hμ : |μ| * ρ ^ 2 ≤ 1) (h0 : 0 ≤ s) (hs : s ≤ ρ) :
    1 / 2 ≤ ∑' n, besselTerm μ s n := by
  have h1 : ∀ n, |besselTerm μ s (n + 1)| ≤ 1 / 4 * (1 / 4) ^ n := fun n => by
    refine (abs_besselTerm_le μ s (n + 1)).trans ?_
    have h2 : (1 : ℝ) ≤ (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
    have h3 : |μ| * s ^ 2 / 4 ≤ 1 / 4 := by
      have : |μ| * s ^ 2 ≤ |μ| * ρ ^ 2 := by gcongr
      linarith
    refine (div_le_self (by positivity) h2).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_left₀ (by positivity) h3 _
  have h4 : HasSum (fun n : ℕ => (1 / 4 : ℝ) * (1 / 4) ^ n) (1 / 3) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 4)
    rwa [show (1 / 4 : ℝ) * (1 - 1 / 4)⁻¹ = 1 / 3 by norm_num] at this
  have h5 := abs_le.1 (tsum_of_norm_bounded (f := fun n => besselTerm μ s (n + 1)) h4 h1)
  rw [(summable_besselTerm μ s).tsum_eq_zero_add]
  have : besselTerm μ s 0 = 1 := by simp [besselTerm]
  linarith [h5.1]

theorem le_mass {μ ρ : ℝ} (hρ : 0 < ρ) (hμ : |μ| * ρ ^ 2 ≤ 1) :
    ρ ^ 2 * (∫ x, ker 1 x) / 2 ≤ mass μ ρ := by
  have hi : Integrable fun x : Plane => ker ρ x * ∑' n, besselTerm μ ‖x‖ n := by
    have e : (fun x : Plane => ker ρ x * ∑' n, besselTerm μ ‖x‖ n) = fun x => ker ρ x *
        (Metric.closedBall 0 ρ).indicator (fun x : Plane => ∑' n, besselTerm μ ‖x‖ n) x := by
      funext x
      by_cases hx : x ∈ Metric.closedBall (0 : Plane) ρ
      · rw [indicator_of_mem hx]
      · rw [mem_closedBall_zero_iff, not_le] at hx
        rw [ker, profile_eq_zero hρ hx.le, zero_mul, zero_mul]
    rw [e]
    refine (integrable_ker hρ).mul_bdd (c := ∑' n : ℕ, (|μ| * ρ ^ 2 / 4) ^ n / n.factorial)
      (((measurable_bessel μ).comp measurable_norm).indicator
        Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable (.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : Plane) ρ
    · rw [indicator_of_mem hx]
      exact abs_bessel_le μ (norm_nonneg x) (mem_closedBall_zero_iff.1 hx)
    · rw [indicator_of_notMem hx, norm_zero]
      exact tsum_nonneg fun n => by positivity
  rw [mul_div_assoc, ← mul_div_assoc, ← integral_ker hρ, div_eq_mul_one_div,
    ← integral_mul_const]
  refine integral_mono ((integrable_ker hρ).mul_const _) hi fun x => ?_
  rcases le_total ‖x‖ ρ with h | h
  · exact mul_le_mul_of_nonneg_left (half_le_bessel hμ (norm_nonneg x) h) (profile_nonneg _ _)
  · simp only [ker, profile_eq_zero hρ h, zero_mul, le_refl]

/-- The kernel reproduces the solutions. -/
theorem conv_ker {V : Set Plane} {μ ρ : ℝ} {v : Plane → ℝ} {y : Plane} (hρ : 0 < ρ)
    (hV : IsOpen V) (hv : ContDiffOn ℝ 2 v V) (heq : ∀ x ∈ V, Δ v x = μ * v x)
    (hy : Metric.closedBall y ρ ⊆ V) : conv (ker ρ) v y = v y * mass μ ρ := by
  have h := Bg.CircleMean.proof V μ v y ρ (profile ρ) hV hv heq hy
    (fun s hs => profile_eq_zero hρ hs.le) ((integrable_ker hρ).comp_sub_right y)
  have e1 : conv (ker ρ) v y = ∫ x, profile ρ ‖x - y‖ * v x := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [ker, smul_eq_mul, norm_sub_rev y x, mul_comm]
  rw [e1, h, mass]
  congr 1
  exact integral_sub_right_eq_self (fun x : Plane => ker ρ x * ∑' n, besselTerm μ ‖x‖ n) y

end PlanarDrift.Harmonic
