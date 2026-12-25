module

public import PlanarDrift.Statements.Good.Ratios
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Target `Good.RingDensity` (`x.s8.psi`, §8.5): the functions `ψ_s = ringDensity s` are smooth
radial probability densities with support in `{s/2 < |y| < s}`. -/

public section

open MeasureTheory Set Metric

namespace PlanarDrift

namespace RatiosA

theorem contDiff_ringProfile : ContDiff ℝ (⊤ : ℕ∞) ringProfile := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun y : Plane => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  exact (expNegInvGlue.contDiff.comp (h1.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub h1))

theorem ringProfile_nonneg (y : Plane) : 0 ≤ ringProfile y :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem ringProfile_radial {y y' : Plane} (h : ‖y‖ = ‖y'‖) : ringProfile y = ringProfile y' := by
  simp only [ringProfile, h]

theorem tsupport_ringProfile :
    tsupport ringProfile ⊆ {y | 1 / 3 ≤ ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ 2 / 3} := by
  refine closure_minimal (fun y hy => ?_) (IsClosed.and
    (isClosed_le continuous_const (by fun_prop)) (isClosed_le (by fun_prop) continuous_const))
  by_contra hn
  refine hy ?_
  rw [mem_ofPred_eq, not_and_or, not_le, not_le] at hn
  rcases hn with h | h
  · rw [ringProfile, expNegInvGlue.zero_of_nonpos (by linarith), zero_mul]
  · rw [ringProfile, expNegInvGlue.zero_of_nonpos (x := 2 / 3 - _) (by linarith), mul_zero]

theorem hasCompactSupport_ringProfile : HasCompactSupport ringProfile :=
  (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset (isClosed_tsupport _) fun y hy => by
    have := (tsupport_ringProfile hy).2
    rw [mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg y]

theorem integral_ringProfile_pos : 0 < ∫ x, ringProfile x := by
  refine contDiff_ringProfile.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hasCompactSupport_ringProfile ringProfile_nonneg (x := EuclideanSpace.single 0 (√(1 / 2))) ?_
  have h : ‖(EuclideanSpace.single 0 (√(1 / 2)) : Plane)‖ ^ 2 = 1 / 2 := by
    rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  rw [ringProfile, h]
  exact (mul_pos (expNegInvGlue.pos_of_pos (by norm_num))
    (expNegInvGlue.pos_of_pos (by norm_num))).ne'

theorem contDiff_ringDensity (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ringDensity s) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_ringProfile.comp (contDiff_const_smul _)))

theorem ringDensity_nonneg (s : ℝ) (y : Plane) : 0 ≤ ringDensity s y :=
  mul_nonneg (by positivity)
    (mul_nonneg (inv_nonneg.2 integral_ringProfile_pos.le) (ringProfile_nonneg _))

/-- The support of `ψ_s` is contained in a closed ring. -/
theorem tsupport_ringDensity {s : ℝ} (hs : 0 < s) :
    tsupport (ringDensity s) ⊆ {y | 1 / 3 * s ^ 2 ≤ ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ 2 / 3 * s ^ 2} := by
  refine closure_minimal (fun y hy => ?_) (IsClosed.and
    (isClosed_le continuous_const (by fun_prop)) (isClosed_le (by fun_prop) continuous_const))
  have h1 : ringProfile (s⁻¹ • y) ≠ 0 := fun h => hy (by simp [ringDensity, h])
  have h2 := tsupport_ringProfile (subset_tsupport _ h1)
  rw [mem_ofPred_eq, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, mul_pow, inv_pow,
    inv_mul_eq_div, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)] at h2
  exact h2

theorem isTest_ringDensity {s : ℝ} (hs : 0 < s) :
    IsTest (annulus 0 (s / 2) s) (ringDensity s) := by
  have hsub : tsupport (ringDensity s) ⊆ annulus 0 (s / 2) s := fun y hy => by
    obtain ⟨h1, h2⟩ := tsupport_ringDensity hs hy
    rw [annulus, mem_ofPred_eq, dist_zero_right]
    constructor
    · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg y) ?_
      nlinarith [pow_pos hs 2]
    · refine lt_of_pow_lt_pow_left₀ 2 hs.le ?_
      nlinarith [pow_pos hs 2]
  refine ⟨contDiff_ringDensity s, ?_, hsub⟩
  exact (isCompact_closedBall (0 : Plane) s).of_isClosed_subset (isClosed_tsupport _)
    fun y hy => (hsub hy).2.le

theorem integral_ringDensity {s : ℝ} (hs : 0 < s) : ∫ y, ringDensity s y = 1 := by
  simp only [ringDensity]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume ringProfile hs.le, finrank_euclideanSpace_fin,
    smul_eq_mul]
  have := integral_ringProfile_pos.ne'
  field_simp

theorem ringDensity_radial (s : ℝ) {y y' : Plane} (h : ‖y‖ = ‖y'‖) :
    ringDensity s y = ringDensity s y' := by
  rw [ringDensity, ringDensity, ringProfile_radial (y := s⁻¹ • y) (y' := s⁻¹ • y')
    (by rw [norm_smul, norm_smul, h])]

theorem ringDensity_scale (s : ℝ) (y : Plane) :
    ringDensity s y = (s ^ 2)⁻¹ * ringDensity 1 (s⁻¹ • y) := by
  simp [ringDensity]

end RatiosA

theorem Good.RingDensity.proof : Good.RingDensity.Stmt := fun s hs =>
  ⟨RatiosA.isTest_ringDensity hs, RatiosA.ringDensity_nonneg s,
    fun _ _ h => RatiosA.ringDensity_radial s h, RatiosA.integral_ringDensity hs,
    RatiosA.ringDensity_scale s⟩

end PlanarDrift
