module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A smooth convex function on the line which vanishes on the negative half line and has slope at
most one, with its two derivatives. For the target `Bg.GreenSquare` (§8.4). -/

public section

open MeasureTheory Set

namespace PlanarDrift.SquareH2

/-- A smooth function `s` which vanishes for `u ≤ 0` and is positive for `u > 0`, with the
derivatives `a = s'` in `[0,1]` and `b = s''`. -/
structure IsProfile (s a b : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) s
  deriv_s : ∀ u, HasDerivAt s (a u) u
  deriv_a : ∀ u, HasDerivAt a (b u) u
  continuous_b : Continuous b
  slope : ∀ u, 0 ≤ a u ∧ a u ≤ 1
  nonneg : ∀ u, 0 ≤ s u
  zero : ∀ u ≤ 0, s u = 0 ∧ a u = 0 ∧ b u = 0
  pos : ∀ u, 0 < u → 0 < s u ∧ 0 < a u
  lipschitz : ∀ u v, |s u - s v| ≤ |u - v|

/-- There is such a function. -/
theorem exists_isProfile : ∃ s a b : ℝ → ℝ, IsProfile s a b := by
  have hc : Continuous Real.smoothTransition := Real.smoothTransition.continuous
  have hi : ∀ u v : ℝ, IntervalIntegrable Real.smoothTransition volume u v :=
    fun u v => hc.intervalIntegrable u v
  have hd : ∀ u, HasDerivAt (fun u => ∫ v in (0 : ℝ)..u, Real.smoothTransition v)
      (Real.smoothTransition u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hi 0 u)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hsm : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have h0 : ∀ u ≤ (0 : ℝ), ∫ v in (0 : ℝ)..u, Real.smoothTransition v = 0 := fun u hu => by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro v hv
    rw [uIcc_of_ge hu] at hv
    exact Real.smoothTransition.zero_of_nonpos hv.2
  have hp : ∀ u, 0 < u → 0 < ∫ v in (0 : ℝ)..u, Real.smoothTransition v := fun u hu =>
    intervalIntegral.intervalIntegral_pos_of_pos_on (hi 0 u)
      (fun v hv => Real.smoothTransition.pos_of_pos hv.1) hu
  refine ⟨fun u => ∫ v in (0 : ℝ)..u, Real.smoothTransition v, Real.smoothTransition,
    deriv Real.smoothTransition, ?_, hd,
    fun u => (hsm.differentiable (by simp) u).hasDerivAt, hsm.continuous_deriv (by simp),
    fun u => ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩, fun u => ?_,
    fun u hu => ⟨h0 u hu, Real.smoothTransition.zero_of_nonpos hu, ?_⟩,
    fun u hu => ⟨hp u hu, Real.smoothTransition.pos_of_pos hu⟩, fun u v => ?_⟩
  · rw [contDiff_infty_iff_deriv]
    exact ⟨fun u => (hd u).differentiableAt, by rwa [funext fun u => (hd u).deriv]⟩
  · rcases le_or_gt u 0 with hu | hu
    · exact (h0 u hu).ge
    · exact (hp u hu).le
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.smoothTransition.zero_of_nonpos hu]
    exact Real.smoothTransition.nonneg v
  · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) (s := univ)
      (fun w _ => (hd w).hasDerivWithinAt) (fun w _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg w)]
        exact Real.smoothTransition.le_one w) convex_univ (mem_univ v) (mem_univ u)
    simpa only [one_mul, Real.norm_eq_abs] using h

end PlanarDrift.SquareH2
