module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! For `Flow.ShortBond.Stmt` (Lemma 7.12, §7.6): the integrals
`J n a = ∫_0^∞ s⁻ⁿ e^{-s-a/s} ds`. The function `J 0` gives the gradient of the kernel of
`(θ-σΔ)⁻¹`. Here: `(J n)' = -J (n+1)`, `a J 2 a = J 0 a`, and the limit at zero. -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift.FlowShort

/-- The integrals `∫_0^∞ s⁻ⁿ e^{-s-a/s} ds`. -/
@[expose] noncomputable def expInt (n : ℕ) (a : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), Real.exp (-s) * ((s ^ n)⁻¹ * Real.exp (-(a / s)))

theorem inv_pow_mul_exp_le (m : ℕ) {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    (s ^ m)⁻¹ * Real.exp (-(c / s)) ≤ m.factorial / c ^ m := by
  have h1 := Real.pow_div_factorial_le_exp (c / s) (by positivity) m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [Real.exp_neg, ← mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hf, div_pow, div_le_iff₀ (by positivity)] at h1
  linarith

theorem integrableOn_exp_neg : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ioi 0) := by
  simpa using integrableOn_exp_neg_Ioi 0

theorem measurable_expInt (n : ℕ) (a : ℝ) :
    Measurable fun s : ℝ => Real.exp (-s) * ((s ^ n)⁻¹ * Real.exp (-(a / s))) := by fun_prop

theorem integrableOn_expInt (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => Real.exp (-s) * ((s ^ n)⁻¹ * Real.exp (-(a / s)))) (Ioi 0) := by
  refine (integrableOn_exp_neg.mul_const (n.factorial / a ^ n)).mono'
    (measurable_expInt n a).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exact inv_pow_mul_exp_le n ha hs

theorem expInt_nonneg (n : ℕ) (a : ℝ) : 0 ≤ expInt n a :=
  setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) => by positivity

theorem expInt_le (n : ℕ) {a : ℝ} (ha : 0 < a) : expInt n a ≤ n.factorial / a ^ n := by
  calc expInt n a ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-s) * (n.factorial / a ^ n) := by
        refine setIntegral_mono_on (integrableOn_expInt n ha) (integrableOn_exp_neg.mul_const _)
          measurableSet_Ioi fun s (hs : 0 < s) => ?_
        gcongr
        exact inv_pow_mul_exp_le n ha hs
    _ = _ := by rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

theorem hasDerivAt_expInt (n : ℕ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (expInt n) (-expInt (n + 1) a) a := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi (a / 2)) (x₀ := a)
    (F := fun a s => Real.exp (-s) * ((s ^ n)⁻¹ * Real.exp (-(a / s))))
    (F' := fun a s => -(Real.exp (-s) * ((s ^ (n + 1))⁻¹ * Real.exp (-(a / s)))))
    (bound := fun s => Real.exp (-s) * ((n + 1).factorial / (a / 2) ^ (n + 1)))
    (Ioi_mem_nhds (by linarith))
    (.of_forall fun x => (measurable_expInt n x).aestronglyMeasurable)
    (integrableOn_expInt n ha) (measurable_expInt (n + 1) a).neg.aestronglyMeasurable ?_
    (integrableOn_exp_neg.mul_const _) ?_).2
  · rwa [integral_neg] at h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) x (hx : a / 2 < x)
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    gcongr
    refine le_trans ?_ (inv_pow_mul_exp_le (n + 1) (by positivity : 0 < a / 2) hs)
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) x _
    have h1 := (((((hasDerivAt_id x).div_const s).neg.exp).const_mul (s ^ n)⁻¹).const_mul
      (Real.exp (-s)))
    refine h1.congr_deriv ?_
    simp only [Pi.neg_apply, id]
    field_simp
    ring

/-- The substitution `s = q/t`. -/
theorem integral_inversion (f : ℝ → ℝ) {q : ℝ} (hq : 0 < q) :
    ∫ t in Ioi (0 : ℝ), q * ((t ^ 2)⁻¹ * f (q / t)) = ∫ s in Ioi (0 : ℝ), f s := by
  have h1 := integral_comp_mul_left_Ioi' f 0 hq
  rw [mul_zero] at h1
  rw [← h1, ← integral_comp_rpow_Ioi (fun y => f (q * y)) (p := -1) (by norm_num),
    integral_const_mul, smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have e : t ^ ((-1 : ℝ) - 1) = (t ^ 2)⁻¹ := by
    rw [show (-1 : ℝ) - 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]
  simp only [e, Real.rpow_neg_one, smul_eq_mul, abs_neg, abs_one, one_mul, div_eq_mul_inv]

theorem expInt_two {a : ℝ} (ha : 0 < a) : a * expInt 2 a = expInt 0 a := by
  unfold expInt
  rw [← integral_inversion _ ha, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have e : a / (a / t) = t := by field_simp
  simp only [e, pow_zero, inv_one, one_mul]
  field_simp

theorem tendsto_expInt_zero : Tendsto (expInt 0) (𝓝[>] 0) (𝓝 1) := by
  rw [← integral_exp_neg_Ioi_zero]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => Real.exp (-s))
    (.of_forall fun x => (measurable_expInt 0 x).aestronglyMeasurable) ?_ integrableOn_exp_neg ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_of_nonneg (by positivity), pow_zero, inv_one, one_mul]
    refine mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
    have : 0 < x / s := by positivity
    linarith
  · filter_upwards with s
    have h : Continuous fun x : ℝ => Real.exp (-s) * ((s ^ 0)⁻¹ * Real.exp (-(x / s))) := by
      fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

end PlanarDrift.FlowShort
