module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries

/-! A continuous function with the period `2π` whose Fourier coefficients decay is close to its
mean. For `Bg.FourierCircle` (§8.5). -/

public section

open MeasureTheory Set Filter Topology
open scoped Real

namespace PlanarDrift.Harmonic

private theorem hasSum_int_pow {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun n : ℤ => q ^ n.natAbs) (1 + 2 * (q / (1 - q))) := by
  have a1 : HasSum (fun n : ℕ => q ^ (n : ℤ).natAbs) (1 - q)⁻¹ := by
    simp only [Int.natAbs_natCast]
    exact hasSum_geometric_of_lt_one h0 h1
  have a2 : HasSum (fun n : ℕ => q ^ (-((n : ℤ) + 1)).natAbs) (q * (1 - q)⁻¹) := by
    have e : (fun n : ℕ => q ^ (-((n : ℤ) + 1)).natAbs) = fun n => q * q ^ n := by
      funext n
      rw [Int.natAbs_neg, ← pow_succ']
      rfl
    rw [e]
    exact (hasSum_geometric_of_lt_one h0 h1).mul_left q
  have h2 : 1 - q ≠ 0 := by linarith
  have h3 : (1 - q)⁻¹ + q * (1 - q)⁻¹ = 1 + 2 * (q / (1 - q)) := by field_simp; ring
  rw [← h3]
  exact HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => q ^ n.natAbs) a1 a2

/-- The norm of a Fourier coefficient through the weights `cos (nθ - α)`. -/
private theorem exists_phase [Fact (0 < 2 * π)] {f : ℝ → ℝ} (hf : Continuous f)
    (F : AddCircle (2 * π) → ℂ) (hF : ∀ θ : ℝ, F θ = f θ) (n : ℤ) :
    ∃ α : ℝ, ‖fourierCoeff F n‖ = (2 * π)⁻¹ * ∫ θ in (-π)..π, Real.cos (n * θ - α) * f θ := by
  set z := fourierCoeff F n with hz
  have hπ : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have e1 : z = ((2 * π)⁻¹ : ℝ) • ∫ θ in (-π)..π, Complex.exp (-(n * θ * Complex.I)) * f θ := by
    rw [hz, fourierCoeff_eq_intervalIntegral F n (-π), one_div,
      show -π + 2 * π = π by ring]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [fourier_coe_apply, hF, smul_eq_mul]
    congr 2
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  obtain ⟨φ, e2⟩ : ∃ φ : ℝ, (‖z‖ : ℂ) = Complex.exp (-(φ * Complex.I)) * z := by
    refine ⟨z.arg, ?_⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    calc (‖z‖ : ℂ) = Complex.exp (-(z.arg * Complex.I)) *
          (‖z‖ * Complex.exp (z.arg * Complex.I)) := by
          rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = _ := by rw [h1]
  refine ⟨-φ, ?_⟩
  have e3 : (‖z‖ : ℂ) = ((2 * π)⁻¹ : ℝ) • ∫ θ in (-π)..π,
      Complex.exp (((-(n * θ + φ) : ℝ) : ℂ) * Complex.I) * f θ := by
    rw [e2]
    conv_lhs => rw [e1]
    rw [mul_smul_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hi : IntervalIntegrable (fun θ : ℝ =>
      Complex.exp (((-(n * θ + φ) : ℝ) : ℂ) * Complex.I) * f θ) volume (-π) π := by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  have e4 := congrArg Complex.re e3
  rw [Complex.ofReal_re, Complex.smul_re, smul_eq_mul] at e4
  rw [e4]
  congr 1
  have h5 := Complex.reCLM.intervalIntegral_comp_comm hi
  simp only [Complex.reCLM_apply] at h5
  rw [← h5]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg, sub_neg_eq_add]

/-- A function with small Fourier coefficients is close to its mean. -/
theorem abs_sub_mean_le {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f (2 * π))
    {A D q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ n : ℤ, n ≠ 0 → ∀ α, ∫ θ in (-π)..π, Real.cos (n * θ - α) * f θ ≤
      2 * π * (A * q ^ n.natAbs + D * (1 / (n : ℝ) ^ 2))) (θ : ℝ) :
    |f θ - (2 * π)⁻¹ * ∫ θ in (-π)..π, f θ| ≤
      2 * A * (q / (1 - q)) + D * ∑' n : ℤ, 1 / (n : ℝ) ^ 2 := by
  have hπ : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have : Fact (0 < 2 * π) := ⟨hπ⟩
  have hp' : Function.Periodic (fun θ => (f θ : ℂ)) (2 * π) := fun θ => by simp only [hp θ]
  let F : C(AddCircle (2 * π), ℂ) := ⟨hp'.lift, continuous_coinduced_dom.2 (by
    change Continuous fun θ : ℝ => (f θ : ℂ)
    fun_prop)⟩
  have hF : ∀ θ : ℝ, F θ = f θ := fun θ => hp'.lift_coe θ
  -- the coefficient of order zero
  have h0 : fourierCoeff F 0 = (((2 * π)⁻¹ * ∫ θ in (-π)..π, f θ : ℝ) : ℂ) := by
    rw [fourierCoeff_eq_intervalIntegral F 0 (-π), one_div, show -π + 2 * π = π by ring]
    simp only [neg_zero, fourier_zero, one_smul, hF]
    rw [intervalIntegral.integral_ofReal, Complex.real_smul]
    push_cast
    rfl
  have hle : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeff F n‖ ≤ A * q ^ n.natAbs + D * (1 / (n : ℝ) ^ 2) := by
    intro n hn
    obtain ⟨α, hα⟩ := exists_phase hf F hF n
    rw [hα, inv_mul_le_iff₀ hπ]
    exact h n hn α
  have hz : Summable fun n : ℤ => 1 / (n : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
  have hs := ((hasSum_int_pow hq0 hq1).mul_left A).add (hz.hasSum.mul_left D)
  -- remove the term of order zero from the majorant
  have hs0 : HasSum (fun n : ℤ => if n = 0 then 0 else A * q ^ n.natAbs + D * (1 / (n : ℝ) ^ 2))
      (2 * A * (q / (1 - q)) + D * ∑' n : ℤ, 1 / (n : ℝ) ^ 2) := by
    have h1 := hs.sub (hasSum_ite_eq (0 : ℤ) A)
    rw [show A * (1 + 2 * (q / (1 - q))) + D * ∑' n : ℤ, 1 / (n : ℝ) ^ 2 - A =
      2 * A * (q / (1 - q)) + D * ∑' n : ℤ, 1 / (n : ℝ) ^ 2 by ring] at h1
    convert h1 using 2 with n
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]
  have hsum : Summable (fourierCoeff F) := by
    refine Summable.of_norm_bounded_eventually hs.summable ?_
    refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
    by_contra hn0
    exact hn (hle n hn0)
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum (θ : AddCircle (2 * π))
  have hd := hpt.sub (hasSum_ite_eq (0 : ℤ) (fourierCoeff F 0))
  have hfin : ‖F θ - fourierCoeff F 0‖ ≤
      2 * A * (q / (1 - q)) + D * ∑' n : ℤ, 1 / (n : ℝ) ^ 2 := by
    rw [← hd.tsum_eq]
    refine tsum_of_norm_bounded hs0 fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ite_false, sub_zero, norm_smul]
      refine le_trans (le_of_eq ?_) (hle n hn)
      rw [fourier_apply, Circle.norm_coe, mul_one]
  rw [hF, h0, ← Complex.ofReal_sub, Complex.norm_real] at hfin
  exact hfin

end PlanarDrift.Harmonic
