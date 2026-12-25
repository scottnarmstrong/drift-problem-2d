module

public import PlanarDrift.Statements.Bg.ProbTilt
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Proof of `Bg.LogMgf`, §13.2: the logarithm of the exponential moment of a sum of
independent centered bounded variables with total variance one is `t²/2` up to `4 β |t|³`. -/

public section

open MeasureTheory ProbabilityTheory

namespace PlanarDrift

namespace LogMgf

/-- `exp (t Z)` is integrable for an almost surely bounded variable `Z`. -/
theorem integrable_exp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {β : ℝ} (hm : Measurable Z) (hb : ∀ᵐ ω ∂P, |Z ω| ≤ β) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * Z ω)) P := by
  refine Integrable.of_bound (by fun_prop) (Real.exp (|t| * β)) ?_
  filter_upwards [hb] with ω h
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  calc t * Z ω ≤ |t * Z ω| := le_abs_self _
    _ = |t| * |Z ω| := abs_mul _ _
    _ ≤ |t| * β := by gcongr

private theorem exp_taylor {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1 - x - x ^ 2 / 2| ≤ |x| ^ 3 := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h0 : 0 ≤ |x| ^ 3 := by positivity
  rw [show Real.exp x - 1 - x - x ^ 2 / 2 = Real.exp x - (1 + x + x ^ 2 / 2) by ring]
  linarith

private theorem log_bound {a e y : ℝ} (hy : 0 ≤ y) (h : |y - a| ≤ e) (h2 : y ^ 2 ≤ 3 * e) :
    |Real.log (1 + y) - a| ≤ 4 * e := by
  have h1 : Real.log (1 + y) ≤ y := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + y by linarith)
    linarith
  have h3 : y - y ^ 2 ≤ Real.log (1 + y) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (show 0 < 1 + y by linarith))
    have h4 : 1 - (1 + y)⁻¹ - (y - y ^ 2) = y ^ 3 / (1 + y) := by
      field_simp
      ring
    have h5 : 0 ≤ y ^ 3 / (1 + y) := by positivity
    linarith
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [h.1, h.2, sq_nonneg y]

/-- One centered variable with `|Z| ≤ β`: `log 𝔼[e^{tZ}] = t² Var Z / 2 + O(β |t|³ Var Z)`. -/
theorem one_variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {β : ℝ} (hm : Measurable Z) (hb : ∀ᵐ ω ∂P, |Z ω| ≤ β)
    (h0 : ∫ ω, Z ω ∂P = 0) {t : ℝ} (ht : |t| * β ≤ 1) :
    |Real.log (mgf Z P t) - t ^ 2 / 2 * Var[Z; P]| ≤ 4 * (β * |t| ^ 3 * Var[Z; P]) := by
  have hβ : 0 ≤ β := by
    obtain ⟨ω, h⟩ := hb.exists
    exact (abs_nonneg _).trans h
  have hv : Var[Z; P] = ∫ ω, Z ω ^ 2 ∂P := variance_of_integral_eq_zero hm.aemeasurable h0
  have hZ : Integrable Z P := Integrable.of_bound hm.aestronglyMeasurable β hb
  have hsq : ∀ᵐ ω ∂P, Z ω ^ 2 ≤ β ^ 2 := by
    filter_upwards [hb] with ω h
    exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  have hZ2 : Integrable (fun ω => Z ω ^ 2) P := by
    refine Integrable.of_bound (by fun_prop) (β ^ 2) ?_
    filter_upwards [hsq] with ω h
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hE := integrable_exp hm hb t
  rw [hv]
  set v := ∫ ω, Z ω ^ 2 ∂P with hvdef
  have hv0 : 0 ≤ v := integral_nonneg fun ω => sq_nonneg _
  have hvβ : v ≤ β ^ 2 := by
    have := integral_mono_ae hZ2 (integrable_const (β ^ 2)) hsq
    simpa using this
  have hI : ∫ ω, (Real.exp (t * Z ω) - 1 - t * Z ω - t ^ 2 / 2 * Z ω ^ 2) ∂P =
      mgf Z P t - 1 - t ^ 2 / 2 * v := by
    have i1 : Integrable (fun ω => Real.exp (t * Z ω) - 1) P := hE.sub (integrable_const _)
    have i2 : Integrable (fun ω => Real.exp (t * Z ω) - 1 - t * Z ω) P :=
      i1.sub (hZ.const_mul t)
    rw [integral_sub i2 (hZ2.const_mul _), integral_sub i1 (hZ.const_mul t),
      integral_sub hE (integrable_const _), integral_const_mul, integral_const_mul, h0]
    simp [mgf, hvdef]
  have herr : |mgf Z P t - 1 - t ^ 2 / 2 * v| ≤ β * |t| ^ 3 * v := by
    rw [← hI, hvdef, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hZ2.const_mul _) ?_
    filter_upwards [hb] with ω h
    have h1 : |t * Z ω| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left h (abs_nonneg t)).trans ht
    have h2 := exp_taylor h1
    rw [Real.norm_eq_abs, show t ^ 2 / 2 * Z ω ^ 2 = (t * Z ω) ^ 2 / 2 by ring]
    refine h2.trans ?_
    rw [abs_mul, mul_pow, show |Z ω| ^ 3 = |Z ω| * Z ω ^ 2 by rw [← sq_abs (Z ω)]; ring]
    calc |t| ^ 3 * (|Z ω| * Z ω ^ 2) ≤ |t| ^ 3 * (β * Z ω ^ 2) := by gcongr
      _ = _ := by ring
  have hy : 0 ≤ mgf Z P t - 1 := by
    have h1 : ∫ ω, (1 + t * Z ω) ∂P ≤ mgf Z P t :=
      integral_mono ((integrable_const _).add (hZ.const_mul t)) hE fun ω => by
        have := Real.add_one_le_exp (t * Z ω)
        simp only
        linarith
    rw [integral_add (integrable_const _) (hZ.const_mul t), integral_const_mul, h0] at h1
    simp at h1
    linarith
  have hT : 0 ≤ |t| := abs_nonneg t
  have hy2 : (mgf Z P t - 1) ^ 2 ≤ 3 * (β * |t| ^ 3 * v) := by
    have h1 : β * |t| ^ 3 * v ≤ t ^ 2 * v := by
      rw [← sq_abs t]
      calc β * |t| ^ 3 * v = (|t| * β) * (|t| ^ 2 * v) := by ring
        _ ≤ 1 * (|t| ^ 2 * v) := by gcongr
        _ = _ := one_mul _
    have h2 : mgf Z P t - 1 ≤ 3 / 2 * (t ^ 2 * v) := by linarith [(abs_le.1 herr).2]
    have h3 : (t ^ 2 * v) ^ 2 ≤ β * |t| ^ 3 * v := by
      rw [← sq_abs t]
      calc (|t| ^ 2 * v) ^ 2 = |t| ^ 4 * v * v := by ring
        _ ≤ |t| ^ 4 * v * β ^ 2 := by gcongr
        _ = (|t| * β) * (β * |t| ^ 3 * v) := by ring
        _ ≤ 1 * (β * |t| ^ 3 * v) := by gcongr
        _ = _ := one_mul _
    have h4 : (mgf Z P t - 1) ^ 2 ≤ (3 / 2 * (t ^ 2 * v)) ^ 2 := by gcongr
    have h5 : 0 ≤ β * |t| ^ 3 * v := by positivity
    linarith [show (3 / 2 * (t ^ 2 * v)) ^ 2 = 9 / 4 * (t ^ 2 * v) ^ 2 by ring]
  simpa using log_bound hy herr hy2

end LogMgf

/-- The values of `H(t) = log 𝔼[e^{tY}]`, §13.2. -/
theorem Bg.LogMgf.proof : Bg.LogMgf.Stmt := by
  refine ⟨4, by norm_num, ?_⟩
  intro Ω ι _ P _ s Z β hm hind hb h0 hvar t ht
  have hsum : ∫ ω, Real.exp (t * ∑ i ∈ s, Z i ω) ∂P = ∏ i ∈ s, mgf (Z i) P t := by
    rw [← hind.mgf_sum hm s]
    simp [mgf]
  have hne : ∀ i ∈ s, mgf (Z i) P t ≠ 0 := fun i hi =>
    (mgf_pos (LogMgf.integrable_exp (hm i) (hb i hi) t)).ne'
  have h2 : t ^ 2 / 2 = ∑ i ∈ s, t ^ 2 / 2 * Var[Z i; P] := by
    rw [← Finset.mul_sum, hvar, mul_one]
  have h3 : 4 * β * |t| ^ 3 = ∑ i ∈ s, 4 * (β * |t| ^ 3 * Var[Z i; P]) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hvar]
    ring
  rw [hsum, Real.log_prod hne, h2, h3, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => LogMgf.one_variable (hm i) (hb i hi) (h0 i hi) ht)

end PlanarDrift
