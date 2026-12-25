module

public import PlanarDrift.Proofs.Elliptic.NormsBasic

/-! The normalized Hölder norm for `Flow.Units` and `Flow.Anchor` (§7.1, §7.2): it is
homogeneous, and the norm of `C^{1/8}` is at most twice the norm of `C^{.99}`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowUnits

variable {E : Type*} [NormedAddCommGroup E]

theorem holderNorm_smul [NormedSpace ℝ E] (α : ℝ) (z : Plane) (l : ℝ) {S : ℝ}
    (hS : 0 ≤ S) (f : Plane → E) :
    holderNorm α z l (fun x => S • f x) = ENNReal.ofReal S * holderNorm α z l f := by
  simp only [holderNorm, ← smul_sub, enorm_smul, Real.enorm_of_nonneg hS, mul_add,
    ENNReal.mul_iSup, mul_div_assoc]
  simp only [mul_left_comm (ENNReal.ofReal (l ^ α))]

private theorem enorm_sub_le_two {x y : Plane} (hx : x ∈ openSquare 0 1)
    (hy : y ∈ openSquare 0 1) : ‖x - y‖ₑ ≤ 2 := by
  have h : ‖x - y‖ ≤ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have h1 (i : Fin 2) : ‖(x - y) i‖ ^ 2 ≤ 1 := by
      have h2 := abs_lt.1 (hx i)
      have h3 := abs_lt.1 (hy i)
      simp only [PiLp.zero_apply, sub_zero] at h2 h3
      rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      nlinarith
    linarith [h1 0, h1 1]
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_ofNat 2)

/-- `‖f‖_{C^{1/8}} ≤ 2 ‖f‖_{C^{.99}}` in the normalized norms. -/
theorem holderNorm_eighth_le (z : Plane) {l : ℝ} (hl : 0 < l) (f : Plane → E) :
    holderNorm (1 / 8) z l f ≤ 2 * holderNorm (99 / 100) z l f := by
  rw [Norms.holderNorm_eq hl, Norms.holderNorm_eq hl]
  simp only [holderNorm, Real.one_rpow, ENNReal.ofReal_one, one_mul, mul_add]
  refine add_le_add (le_mul_of_one_le_left' one_le_two) ?_
  simp only [ENNReal.mul_iSup]
  refine iSup_mono fun x => iSup_mono fun hx => iSup_mono fun y => iSup_mono fun hy => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have h0 : ‖x - y‖ₑ ≠ 0 := by simpa [sub_eq_zero] using hxy
  have h1 : (‖x - y‖ₑ ^ (1 / 8 : ℝ))⁻¹ ≤ 2 * (‖x - y‖ₑ ^ (99 / 100 : ℝ))⁻¹ := by
    rw [← ENNReal.rpow_neg, ← ENNReal.rpow_neg,
      show (-(1 / 8) : ℝ) = 173 / 200 + -(99 / 100) by norm_num,
      ENNReal.rpow_add _ _ h0 enorm_ne_top]
    refine mul_le_mul_left ?_ _
    calc ‖x - y‖ₑ ^ (173 / 200 : ℝ) ≤ 2 ^ (173 / 200 : ℝ) :=
          ENNReal.rpow_le_rpow (enorm_sub_le_two hx hy) (by norm_num)
      _ ≤ 2 ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ = 2 := ENNReal.rpow_one 2
  calc _ ≤ ‖f (z + l • x) - f (z + l • y)‖ₑ * (2 * (‖x - y‖ₑ ^ (99 / 100 : ℝ))⁻¹) :=
        mul_le_mul_right h1 _
    _ = _ := by rw [ENNReal.div_eq_inv_mul]; ring

end PlanarDrift.FlowUnits
