module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The rate `(log log R / log R)^{1/2}` of Theorem A for `R ≥ 4`: it is decreasing up to a factor,
it is larger than `(log R)⁻¹`, and it is small only for large `R`. For the proof of `Drift.Common`,
Step 3 of the proof of Theorem A, §4.6. -/

public section

namespace PlanarDrift.Common

/-- `log R ≥ 1` and `log log R ≥ 1/4` for `R ≥ 4`. -/
lemma log_bounds {R : ℝ} (hR : 4 ≤ R) :
    1 ≤ Real.log R ∧ 1 / 4 ≤ Real.log (Real.log R) := by
  have h2 := Real.log_two_gt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h1 : 4 / 3 ≤ Real.log R := by
    have := Real.log_le_log (by norm_num) hR
    linarith
  refine ⟨by linarith, ?_⟩
  have h3 := Real.one_sub_inv_le_log_of_pos (show 0 < Real.log R by linarith)
  have h5 : (Real.log R)⁻¹ ≤ (4 / 3)⁻¹ := inv_anti₀ (by norm_num) h1
  norm_num at h5 ⊢
  linarith

/-- The rate is positive. -/
lemma rate_pos {R : ℝ} (hR : 4 ≤ R) : 0 < √(Real.log (Real.log R) / Real.log R) := by
  obtain ⟨h1, h2⟩ := log_bounds hR
  exact Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))

/-- The rate is decreasing up to the factor `3`. -/
lemma rate_le {R S : ℝ} (hR : 4 ≤ R) (hRS : R ≤ S) :
    √(Real.log (Real.log S) / Real.log S) ≤ 3 * √(Real.log (Real.log R) / Real.log R) := by
  obtain ⟨h1, h2⟩ := log_bounds hR
  have h3 : Real.log R ≤ Real.log S := Real.log_le_log (by linarith) hRS
  set a := Real.log R
  set s := Real.log S
  have ha : 0 < a := by linarith
  have hs : 0 < s := by linarith
  have h4 : Real.log s ≤ Real.log a + s / a := by
    have := Real.log_le_sub_one_of_pos (div_pos hs ha)
    rw [Real.log_div hs.ne' ha.ne'] at this
    linarith
  have h5 : Real.log s / s ≤ 3 ^ 2 * (Real.log a / a) := by
    calc Real.log s / s ≤ (Real.log a + s / a) / s := by gcongr
      _ = Real.log a / s + 1 / a := by field_simp
      _ ≤ Real.log a / a + 4 * Real.log a / a := by
          gcongr
          linarith
      _ = 5 * (Real.log a / a) := by ring
      _ ≤ _ := by
          have : 0 ≤ Real.log a / a := div_nonneg (by linarith) ha.le
          linarith
  calc _ ≤ √(3 ^ 2 * (Real.log a / a)) := Real.sqrt_le_sqrt h5
    _ = _ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- `(log R)⁻¹` is at most twice the rate. -/
lemma inv_log_le_rate {R : ℝ} (hR : 4 ≤ R) :
    (Real.log R)⁻¹ ≤ 2 * √(Real.log (Real.log R) / Real.log R) := by
  obtain ⟨h1, h2⟩ := log_bounds hR
  set a := Real.log R
  have ha : 0 < a := by linarith
  have h3 : a⁻¹ / 2 ≤ √(Real.log a / a) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h4 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have h5 : 0 < a⁻¹ := inv_pos.2 ha
    have h6 : 1 / 4 * a⁻¹ ≤ Real.log a * a⁻¹ := by gcongr
    rw [div_eq_mul_inv (Real.log a)]
    nlinarith
  linarith

/-- If the rate is at least `c`, then `R ≤ exp(4/c⁴)`. -/
lemma le_exp_of_le_rate {R c : ℝ} (hR : 4 ≤ R) (hc : 0 < c)
    (h : c ≤ √(Real.log (Real.log R) / Real.log R)) : R ≤ Real.exp (4 / c ^ 4) := by
  obtain ⟨h1, h2⟩ := log_bounds hR
  rw [← Real.log_le_iff_le_exp (by linarith)]
  set a := Real.log R
  have ha : 0 < a := by linarith
  have h3 : c ^ 2 ≤ Real.log a / a := by
    rwa [Real.le_sqrt' hc] at h
  have hq : 0 < √a := Real.sqrt_pos.2 ha
  have h4 : Real.log a ≤ 2 * √a := by
    have := Real.log_le_sub_one_of_pos hq
    rw [Real.log_sqrt ha.le] at this
    linarith
  have h5 : √a ^ 2 = a := Real.sq_sqrt ha.le
  rw [le_div_iff₀ ha] at h3
  have h6 : c ^ 2 * √a ≤ 2 := by
    refine le_of_mul_le_mul_right ?_ hq
    calc c ^ 2 * √a * √a = c ^ 2 * √a ^ 2 := by ring
      _ ≤ 2 * √a := by rw [h5]; linarith
  rw [le_div_iff₀ (by positivity)]
  calc a * c ^ 4 = (c ^ 2 * √a) ^ 2 := by rw [mul_pow, h5]; ring
    _ ≤ 2 ^ 2 := by gcongr
    _ = 4 := by norm_num

end PlanarDrift.Common
