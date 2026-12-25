module

public import PlanarDrift.Defs.Running
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! The numbers of the range `1 ≤ r ≤ η^{-2/5}`, §5.1: `ηr` is small, `(ηr)² ≤ η`,
`η ≤ C g_r^{1/2}`, `r ≤ g_r⁻¹` and `1 + log r ≤ log g_r⁻¹`. -/

public section

namespace PlanarDrift.SmallB

theorem exists_scales {Q c : ℝ} (hQ : 0 < Q) (hc : 0 < c) (D : ℝ) : ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η r : ℝ, 0 < η → η ≤ η₀ → 1 ≤ r → r ≤ η ^ (-(2 / 5) : ℝ) →
      η * r ≤ c ∧ (η * r) ^ 2 ≤ η ∧ 0 < coupling η Q r ∧
      η ≤ √(8 * Real.pi / Q) * √(coupling η Q r) ∧ D ≤ (coupling η Q r)⁻¹ ∧
      r ≤ (coupling η Q r)⁻¹ ∧ 1 + Real.log r ≤ Real.log (coupling η Q r)⁻¹ := by
  have hπ := Real.pi_pos
  refine ⟨min (min 1 (c ^ 5)) (min (4 * Real.pi / (3 * Q)) (4 * Real.pi / (Q * (|D| + 1)))),
    by positivity, fun η r hη hη0 hr hrη => ?_⟩
  have h1 : η ≤ 1 := hη0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : η ≤ c ^ 5 := hη0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : η ≤ 4 * Real.pi / (3 * Q) := hη0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : η ≤ 4 * Real.pi / (Q * (|D| + 1)) :=
    hη0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr0 : 0 < r := one_pos.trans_le hr
  have r2 : r ^ 2 ≤ η⁻¹ := by
    refine (pow_le_pow_left₀ hr0.le hrη 2).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hη h1 (by norm_num)
  have r5 : r ^ 5 ≤ (η ^ 2)⁻¹ := by
    refine (pow_le_pow_left₀ hr0.le hrη 5).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le, ← Real.rpow_natCast, ← Real.rpow_neg hη.le]
    norm_num
  have r1 : r ≤ η⁻¹ := (le_self_pow₀ hr two_ne_zero).trans r2
  set a := 4 * Real.pi / (η ^ 2 * Q) with ha
  have hg : (coupling η Q r)⁻¹ = a + Real.log r := by
    rw [coupling, idealCoupling, max_eq_right hr, inv_inv, inv_div]
  have hlog0 : 0 ≤ Real.log r := Real.log_nonneg hr
  have ha0 : 0 < a := by positivity
  have hgpos : 0 < coupling η Q r := inv_pos.1 (by rw [hg]; positivity)
  have a3 : 3 * η⁻¹ ≤ a := by
    rw [le_div_iff₀ (by positivity)] at h3
    rw [ha, le_div_iff₀ (by positivity)]
    have : 3 * η⁻¹ * (η ^ 2 * Q) = η * (3 * Q) := by field_simp
    linarith
  have aD : |D| + 1 ≤ a := by
    rw [le_div_iff₀ (by positivity)] at h4
    rw [ha, le_div_iff₀ (by positivity)]
    have h5 : (|D| + 1) * (η ^ 2 * Q) = η * (η * (Q * (|D| + 1))) := by ring
    have h6 : 0 ≤ η * (Q * (|D| + 1)) := by positivity
    rw [h5]
    exact (mul_le_of_le_one_left h6 h1).trans h4
  have hηi : 0 < η⁻¹ := by positivity
  have her : Real.exp 1 * r ≤ a := by
    refine le_trans ?_ a3
    exact mul_le_mul Real.exp_one_lt_three.le r1 hr0.le (by norm_num)
  refine ⟨?_, ?_, hgpos, ?_, ?_, ?_, ?_⟩
  · refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hc.le (le_trans ?_ h2)
    calc (η * r) ^ 5 = η ^ 5 * r ^ 5 := mul_pow _ _ _
      _ ≤ η ^ 5 * (η ^ 2)⁻¹ := by gcongr
      _ = η * η ^ 2 := by field_simp
      _ ≤ η * 1 := by gcongr; exact pow_le_one₀ hη.le h1
      _ = η := mul_one _
  · calc (η * r) ^ 2 = η ^ 2 * r ^ 2 := mul_pow _ _ _
      _ ≤ η ^ 2 * η⁻¹ := by gcongr
      _ = η := by field_simp
  · rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    have h5 : (coupling η Q r)⁻¹ ≤ 2 * a := by
      rw [hg]
      linarith [Real.log_le_self hr0.le]
    have h6 : (2 * a)⁻¹ ≤ coupling η Q r := inv_le_of_inv_le₀ hgpos h5
    calc η ^ 2 = 8 * Real.pi / Q * (2 * a)⁻¹ := by rw [ha]; field_simp; norm_num
      _ ≤ _ := by gcongr
  · rw [hg]
    linarith [le_abs_self D]
  · rw [hg]
    linarith
  · have h7 : 1 + Real.log r = Real.log (Real.exp 1 * r) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hr0.ne', Real.log_exp]
    rw [h7, hg]
    exact Real.log_le_log (by positivity) (by linarith)

end PlanarDrift.SmallB
