module

public import PlanarDrift.Defs.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Integrals of exponentials over the plane: the moments of `e^{-κ|z|/ℓ}`, and the right side of
(9.7), §9.1, for a function whose gradient is supported in a disk. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift.DensOctave

private lemma integrable_pow_mul_exp_one (k : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Integrable fun z : Plane => ‖z‖ ^ k * Real.exp (-(κ * ‖z‖)) := by
  have h1 : Integrable fun x : Plane => (1 + ‖x‖) ^ (-3 : ℝ) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine (h1.const_mul (Real.exp κ * ((k + 3).factorial / κ ^ (k + 3)))).mono'
    (by fun_prop : Continuous fun z : Plane => ‖z‖ ^ k * Real.exp (-(κ * ‖z‖))).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  set u := 1 + ‖z‖ with hu
  have hu0 : 0 < u := by positivity
  have h2 := Real.pow_div_factorial_le_exp (κ * u) (by positivity) (k + 3)
  have h3 : Real.exp (-(κ * ‖z‖)) = Real.exp κ * (Real.exp (κ * u))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add, hu]; congr 1; ring
  have h4 : (Real.exp (κ * u))⁻¹ ≤ (k + 3).factorial / (κ * u) ^ (k + 3) := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) h2
  rw [h3, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast]
  calc _ ≤ u ^ k * (Real.exp κ * ((k + 3).factorial / (κ * u) ^ (k + 3))) := by
        gcongr
        rw [hu]; linarith
    _ = _ := by rw [mul_pow, pow_add u]; field_simp

/-- The moments of `e^{-κ|z|/ℓ}`. -/
lemma exists_exp_moment (k : ℕ) {κ : ℝ} (hκ : 0 < κ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ℓ : ℝ, 0 < ℓ →
    Integrable (fun z : Plane => ‖z‖ ^ k * Real.exp (-(κ * (‖z‖ / ℓ)))) ∧
      ∫ z : Plane, ‖z‖ ^ k * Real.exp (-(κ * (‖z‖ / ℓ))) ≤ K * ℓ ^ (k + 2) := by
  have h0 := integrable_pow_mul_exp_one k hκ
  refine ⟨∫ z : Plane, ‖z‖ ^ k * Real.exp (-(κ * ‖z‖)), integral_nonneg fun _ => by positivity,
    fun ℓ hℓ => ?_⟩
  have e (z : Plane) : ‖z‖ ^ k * Real.exp (-(κ * (‖z‖ / ℓ))) =
      ℓ ^ k * (‖ℓ⁻¹ • z‖ ^ k * Real.exp (-(κ * ‖ℓ⁻¹ • z‖))) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_mul_eq_div,
      inv_pow, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  simp only [e]
  refine ⟨(h0.comp_smul (inv_ne_zero hℓ.ne')).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul volume
    (fun z : Plane => ‖z‖ ^ k * Real.exp (-(κ * ‖z‖))), finrank_euclideanSpace_fin, inv_pow,
    inv_inv, abs_of_nonneg (by positivity), smul_eq_mul]
  apply le_of_eq
  ring

lemma volume_real_closedBall (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, mul_comm]
  simp [Real.pi_pos.le]

/-- The right side of (9.7) if the support of `∇f` lies in a disk of radius `ρ`. -/
lemma exists_kill_integral {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (ℓ ρ n : ℝ) (a : Plane) (S : Set Plane), 0 < ℓ → 0 ≤ ρ → 0 ≤ n → S.Nonempty →
      S ⊆ closedBall a ρ →
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(c * max n (infDist x S / ℓ)))) ≤
        ENNReal.ofReal (K * (ρ ^ 2 + ℓ ^ 2) * Real.exp (-(c / 2 * n))) := by
  obtain ⟨K, hK, h⟩ := exists_exp_moment 0 (κ := c / 4) (by positivity)
  refine ⟨4 * Real.pi + K, by positivity, fun ℓ ρ n a S hℓ hρ hn hS hSa => ?_⟩
  obtain ⟨h1, h2⟩ := h ℓ hℓ
  simp only [pow_zero, one_mul, zero_add] at h1 h2
  have h1' := h1.comp_sub_right a
  have h2' : ∫ z : Plane, Real.exp (-(c / 4 * (‖z - a‖ / ℓ))) ≤ K * ℓ ^ 2 := by
    rwa [integral_sub_right_eq_self (fun z : Plane => Real.exp (-(c / 4 * (‖z‖ / ℓ)))) a]
  set B := closedBall a (2 * ρ)
  have hi : Integrable (B.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have key (x : Plane) : Real.exp (-(c * max n (infDist x S / ℓ))) ≤ Real.exp (-(c / 2 * n)) *
      (B.indicator (fun _ => (1 : ℝ)) x + Real.exp (-(c / 4 * (‖x - a‖ / ℓ)))) := by
    have hD : 0 ≤ infDist x S / ℓ := div_nonneg infDist_nonneg hℓ.le
    have h3 : Real.exp (-(c * max n (infDist x S / ℓ))) ≤
        Real.exp (-(c / 2 * n)) * Real.exp (-(c / 2 * (infDist x S / ℓ))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [le_max_left n (infDist x S / ℓ), le_max_right n (infDist x S / ℓ)]
    refine h3.trans ?_
    gcongr
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      have : Real.exp (-(c / 2 * (infDist x S / ℓ))) ≤ 1 :=
        Real.exp_le_one_iff.2 (by rw [neg_nonpos]; positivity)
      linarith [Real.exp_pos (-(c / 4 * (‖x - a‖ / ℓ)))]
    · rw [indicator_of_notMem hx, zero_add]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h4 : 2 * ρ < ‖x - a‖ := by rwa [mem_closedBall, not_le, dist_eq_norm] at hx
      have h5 : ‖x - a‖ / 2 ≤ infDist x S := by
        refine (le_infDist hS).2 fun y hy => ?_
        have h6 := mem_closedBall.1 (hSa hy)
        have h7 := dist_triangle x y a
        rw [← dist_eq_norm] at h4 ⊢
        linarith
      calc c / 4 * (‖x - a‖ / ℓ) = c / 2 * (‖x - a‖ / 2 / ℓ) := by ring
        _ ≤ _ := by gcongr
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ ∫ x, Real.exp (-(c / 2 * n)) *
          (B.indicator (fun _ => (1 : ℝ)) x + Real.exp (-(c / 4 * (‖x - a‖ / ℓ)))) := by
          refine integral_mono_of_nonneg (.of_forall fun _ => (Real.exp_pos _).le)
            ((hi.add h1').const_mul _) (.of_forall key)
      _ = Real.exp (-(c / 2 * n)) * (Real.pi * (2 * ρ) ^ 2 +
            ∫ z : Plane, Real.exp (-(c / 4 * (‖z - a‖ / ℓ)))) := by
          rw [integral_const_mul, integral_add hi h1',
            integral_indicator_const _ measurableSet_closedBall,
            volume_real_closedBall _ (by positivity), smul_eq_mul, mul_one]
      _ ≤ Real.exp (-(c / 2 * n)) * (Real.pi * (2 * ρ) ^ 2 + K * ℓ ^ 2) := by gcongr
      _ ≤ _ := by
          rw [mul_comm]
          gcongr
          have := Real.pi_pos
          nlinarith [mul_nonneg hK (sq_nonneg ρ), mul_nonneg this.le (sq_nonneg ℓ)]
  · refine ((hi.add h1').const_mul (Real.exp (-(c / 2 * n)))).mono' ?_ (.of_forall fun x => ?_)
    · exact (by fun_prop : Continuous fun x : Plane =>
        Real.exp (-(c * max n (infDist x S / ℓ)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact key x
  · exact .of_forall fun _ => (Real.exp_pos _).le

end PlanarDrift.DensOctave
