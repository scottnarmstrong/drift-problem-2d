module

public import PlanarDrift.Statements.Model.Killed
import PlanarDrift.Proofs.Model.KilledB.Basic
import PlanarDrift.Proofs.Model.KilledB.Order

/-! Polynomial moments of the resolvents, and truncation of functions of polynomial growth, for
`Killed.Difference` (§5.2, §7.1, §11.4). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.KilledB

variable {U V : Set Plane} {η r : ℝ} {b : Plane → Plane}

private theorem pow_le_exp (m : ℕ) {a : ℝ} (ha : 0 < a) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ t : ℝ, 0 ≤ t → (1 + t) ^ m ≤ K * Real.exp (a * t) := by
  refine ⟨m.factorial * (a ^ m)⁻¹ * Real.exp a, by positivity, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (a * (1 + t)) (by positivity) m
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
  calc (1 + t) ^ m = (a ^ m)⁻¹ * (a ^ m * (1 + t) ^ m) := by field_simp
    _ ≤ (a ^ m)⁻¹ * (Real.exp a * Real.exp (a * t) * m.factorial) := by gcongr
    _ = _ := by ring

/-- Polynomial moments of the resolvent in the plane. -/
theorem exists_moment (hL : Resolvent.Law.Stmt) (hr : 0 < r) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x,
      Integrable (fun y => (1 + ‖y‖) ^ m) (resolventLaw η b r x) ∧
      ∫ y, (1 + ‖y‖) ^ m ∂(resolventLaw η b r x) ≤ K * (1 + ‖x‖) ^ m := by
  obtain ⟨C, c, hc, H⟩ := law_all hL (|η| * r)
  obtain ⟨K, hK, hKe⟩ := pow_le_exp m (div_pos hc hr)
  refine ⟨K * |C|, by positivity, fun x => ?_⟩
  obtain ⟨-, h1⟩ := H η r b hr le_rfl hb hb1 x
  have hm : AEStronglyMeasurable (fun y => Real.exp (c * ‖y - x‖ / r)) (resolventLaw η b r x) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hi : Integrable (fun y => Real.exp (c * ‖y - x‖ / r)) (resolventLaw η b r x) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => (Real.exp_pos _).le)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  have hle : ∫ y, Real.exp (c * ‖y - x‖ / r) ∂(resolventLaw η b r x) ≤ |C| := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => (Real.exp_pos _).le) hm]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans ?_
    rw [ENNReal.toReal_ofReal']
    exact max_le (le_abs_self C) (abs_nonneg C)
  have hpt : ∀ y, (1 + ‖y‖) ^ m ≤
      (1 + ‖x‖) ^ m * K * Real.exp (c * ‖y - x‖ / r) := fun y => by
    have e : c * ‖y - x‖ / r = c / r * ‖y - x‖ := by ring
    rw [e, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hKe _ (norm_nonneg (y - x))) (by positivity))
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    have h2 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
    nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg (y - x))]
  have hi' : Integrable (fun y => (1 + ‖y‖) ^ m) (resolventLaw η b r x) := by
    refine (hi.const_mul ((1 + ‖x‖) ^ m * K)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt y
  refine ⟨hi', (integral_mono hi' (hi.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul]
  calc _ ≤ (1 + ‖x‖) ^ m * K * |C| := by gcongr
    _ = _ := by ring

/-- The truncation of `f` to a ball. -/
noncomputable def trunc (f : Plane → ℝ) (k : ℕ) : Plane → ℝ := (Metric.ball 0 k).indicator f

theorem memLp_trunc {f : Plane → ℝ} {B : ℝ} {n : ℕ} (hf : AEStronglyMeasurable f volume)
    (hB : ∀ᵐ x, |f x| ≤ B * (1 + ‖x‖) ^ n) (k : ℕ) (U : Set Plane) :
    MemLp (trunc f k) 2 (volume.restrict U) := by
  refine MemLp.mono_measure Measure.restrict_le_self ?_
  rw [trunc, memLp_indicator_iff_restrict measurableSet_ball]
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Plane) k)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  refine MemLp.of_bound hf.restrict (|B| * (1 + k) ^ n) ?_
  filter_upwards [ae_restrict_of_ae hB, ae_restrict_mem measurableSet_ball] with x hx hxk
  rw [Real.norm_eq_abs]
  refine hx.trans (mul_le_mul (le_abs_self B) ?_ (by positivity) (abs_nonneg B))
  have := (mem_ball_zero_iff.1 hxk).le
  gcongr

/-- The error of a truncation is of order `1/(1+k)`, locally uniformly. -/
theorem exists_trunc_bound (hL : Resolvent.Law.Stmt) (hr : 0 < r) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) {f : Plane → ℝ} {B : ℝ} {n : ℕ} (hf : AEStronglyMeasurable f volume)
    (hB : ∀ᵐ x, |f x| ≤ B * (1 + ‖x‖) ^ n) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : Set Plane) (k : ℕ) (x : Plane),
      |killedMean U η b r (trunc f k) x - killedMean U η b r f x| ≤
        K * (1 + ‖x‖) ^ (n + 1) / (1 + k) := by
  obtain ⟨K, hK, H⟩ := exists_moment (η := η) hL hr hb hb1 (n + 1)
  refine ⟨|B| * K, by positivity, fun U k x => ?_⟩
  obtain ⟨hi, hle⟩ := H x
  have hsub := killedLaw_le_resolventLaw (η := η) (b := b) U r x
  have hac := killedLaw_absolutelyContinuous U η b r x
  have hB' : ∀ᵐ y ∂killedLaw U η b r x, |f y| ≤ B * (1 + ‖y‖) ^ n := hac.ae_le hB
  have hfm := hf.mono_ac hac
  have hi1 := hi.mono_measure hsub
  have hif : Integrable f (killedLaw U η b r x) := by
    refine (hi1.const_mul |B|).mono' hfm (hB'.mono fun y hy => ?_)
    rw [Real.norm_eq_abs]
    refine hy.trans (mul_le_mul (le_abs_self B) ?_ (by positivity) (abs_nonneg B))
    exact pow_le_pow_right₀ (by linarith [norm_nonneg y]) n.le_succ
  have hit : Integrable (trunc f k) (killedLaw U η b r x) := hif.indicator measurableSet_ball
  rw [killedMean, killedMean, ← integral_sub hit hif]
  have hpt : ∀ᵐ y ∂killedLaw U η b r x,
      ‖trunc f k y - f y‖ ≤ |B| / (1 + k) * (1 + ‖y‖) ^ (n + 1) := by
    filter_upwards [hB'] with y hy
    by_cases hyk : y ∈ Metric.ball (0 : Plane) k
    · rw [trunc, indicator_of_mem hyk, sub_self, norm_zero]
      positivity
    · rw [trunc, indicator_of_notMem hyk, zero_sub, norm_neg, Real.norm_eq_abs]
      have h1 : (k : ℝ) ≤ ‖y‖ := by simpa using hyk
      calc |f y| ≤ |B| * (1 + ‖y‖) ^ n := hy.trans (by gcongr; exact le_abs_self B)
        _ = |B| / (1 + k) * ((1 + ‖y‖) ^ n * (1 + k)) := by field_simp
        _ ≤ |B| / (1 + k) * ((1 + ‖y‖) ^ n * (1 + ‖y‖)) := by gcongr
        _ = _ := by rw [pow_succ]
  refine (norm_integral_le_of_norm_le (hi1.const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  have h2 : ∫ y, (1 + ‖y‖) ^ (n + 1) ∂killedLaw U η b r x ≤ K * (1 + ‖x‖) ^ (n + 1) :=
    (integral_mono_measure hsub (Eventually.of_forall fun y => by positivity) hi).trans hle
  calc _ ≤ |B| / (1 + k) * (K * (1 + ‖x‖) ^ (n + 1)) := by gcongr
    _ = _ := by ring

end PlanarDrift.KilledB
