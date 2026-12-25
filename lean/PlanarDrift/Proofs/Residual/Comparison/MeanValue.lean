module

public import PlanarDrift.Proofs.Bg.Harmonic.CircleMean
public import PlanarDrift.Proofs.Bg.Spaces.Test
public import PlanarDrift.Statements.Residual.Comparison
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Target `Residual.MeanValue`, §11.3: the mean value formula for `Δv = κ v`.

The function is `Φ = w / m` with one smooth radial weight `w`, `∫ w = 1`, and the number
`m = ∫ w(x) I₀(√κ |x|) dx ≥ 1`. So no Bessel function depends on a point, and the bounds of the
derivatives of `Φ` are those of `w`. The formula is `Bg.CircleMean`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Laplacian RealInnerProductSpace

namespace PlanarDrift.Comparison

open Spaces

/-- The radial weight, supported in the disk with radius `3/4`. -/
@[expose] noncomputable def weight (s : ℝ) : ℝ := Real.smoothTransition (1 / 2 - s ^ 2)

lemma weight_nonneg (s : ℝ) : 0 ≤ weight s := Real.smoothTransition.nonneg _

lemma weight_eq_zero {s : ℝ} (h : 3 / 4 ≤ s) : weight s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

lemma weight_pos {s : ℝ} (h : 0 ≤ s) (h' : s ≤ 1 / 2) : 0 < weight s :=
  Real.smoothTransition.pos_of_pos (by nlinarith)

lemma contDiff_weight : ContDiff ℝ (⊤ : ℕ∞) fun x : Plane => weight ‖x‖ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma tsupport_weight : tsupport (fun x : Plane => weight ‖x‖) ⊆ Metric.closedBall 0 (3 / 4) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hx (weight_eq_zero (not_le.1 h).le)

lemma hasCompactSupport_weight : HasCompactSupport fun x : Plane => weight ‖x‖ :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) tsupport_weight

/-- The factor `I₀(√κ |x|)`. -/
@[expose] noncomputable def factor (κ : ℝ) (x : Plane) : ℝ :=
  ∑' n : ℕ, (κ * ‖x‖ ^ 2 / 4) ^ n / (n.factorial : ℝ) ^ 2

lemma term_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (n : ℕ) :
    ‖t ^ n / (n.factorial : ℝ) ^ 2‖ ≤ (1 : ℝ) ^ n / n.factorial := by
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  rw [Real.norm_of_nonneg (by positivity), one_pow]
  refine div_le_div₀ zero_le_one (pow_le_one₀ h0 h1) (by linarith) ?_
  nlinarith

lemma arg_mem {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 2) {x : Plane} (hx : x ∈ Metric.closedBall 0 1) :
    0 ≤ κ * ‖x‖ ^ 2 / 4 ∧ κ * ‖x‖ ^ 2 / 4 ≤ 1 := by
  rw [mem_closedBall_zero_iff] at hx
  have h1 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  have h0 := hκ.1
  refine ⟨by positivity, ?_⟩
  nlinarith [hκ.2, sq_nonneg ‖x‖]

lemma continuousOn_factor {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 2) :
    ContinuousOn (factor κ) (Metric.closedBall 0 1) :=
  continuousOn_tsum (fun n => by fun_prop) (Real.summable_pow_div_factorial 1)
    fun n x hx => term_le (arg_mem hκ hx).1 (arg_mem hκ hx).2 n

lemma le_factor {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 2) {x : Plane} (hx : x ∈ Metric.closedBall 0 1) :
    1 + κ * ‖x‖ ^ 2 / 4 ≤ factor κ x := by
  obtain ⟨h0, h1⟩ := arg_mem hκ hx
  have hs : Summable fun n : ℕ => (κ * ‖x‖ ^ 2 / 4) ^ n / (n.factorial : ℝ) ^ 2 :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial 1) (term_le h0 h1)
  have := hs.sum_le_tsum (Finset.range 2) fun n _ => by positivity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial,
    Nat.cast_one, one_pow, div_one, zero_add, mul_one] at this
  exact this

lemma weight_mul_eq (g : Plane → ℝ) :
    ∫ x, weight ‖x‖ * g x = ∫ x in Metric.closedBall 0 1, weight ‖x‖ * g x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [weight_eq_zero (by linarith), zero_mul]).symm

lemma integrable_weight_mul {g : Plane → ℝ} (hg : ContinuousOn g (Metric.closedBall 0 1)) :
    IntegrableOn (fun x : Plane => weight ‖x‖ * g x) (Metric.closedBall 0 1) :=
  (contDiff_weight.continuous.continuousOn.mul hg).integrableOn_compact (isCompact_closedBall _ _)

lemma integral_weight_pos {g : Plane → ℝ} (hg : Continuous g) (h0 : ∀ x, 0 ≤ g x)
    {x₀ : Plane} (hx : ‖x₀‖ ≤ 1 / 2) (h1 : g x₀ ≠ 0) : 0 < ∫ x : Plane, weight ‖x‖ * g x :=
  (contDiff_weight.continuous.mul hg).integral_pos_of_hasCompactSupport_nonneg_nonzero
    hasCompactSupport_weight.mul_right (fun x => mul_nonneg (weight_nonneg _) (h0 x))
    (mul_ne_zero (weight_pos (norm_nonneg _) hx).ne' h1)

theorem _root_.PlanarDrift.Residual.MeanValue.proof : Residual.MeanValue.Stmt := by
  -- the mass and the second moment of the weight
  set A := ∫ x : Plane, weight ‖x‖ * 1 with hA
  set B := ∫ x : Plane, weight ‖x‖ * ‖x‖ ^ 2 with hB
  have hA0 : 0 < A := integral_weight_pos continuous_const (fun _ => zero_le_one) (x₀ := 0)
    (by simp) one_ne_zero
  have hB0 : 0 < B := integral_weight_pos (by fun_prop) (fun x => by positivity)
    (x₀ := EuclideanSpace.single 0 (1 / 2 : ℝ)) (by simp) (by simp)
  -- bounds of the derivatives
  have hbd : ∀ j : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ j (fun x : Plane => weight ‖x‖) x‖ ≤ M :=
    fun j => (contDiff_weight.continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
        (hasCompactSupport_weight.iteratedFDeriv j)
  choose M hM using hbd
  set K := 1 + ∑ j ∈ Finset.range 11, |M j| with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hMK : ∀ j ≤ 10, ∀ x, ‖iteratedFDeriv ℝ j (fun x : Plane => weight ‖x‖) x‖ ≤ K :=
    fun j hj x => (hM j x).trans ((le_abs_self _).trans ((Finset.single_le_sum
      (f := fun j => |M j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))).trans
      (le_add_of_nonneg_left zero_le_one)))
  refine ⟨K / A, B / (A * 8 + B) / 2, by positivity, by positivity, fun κ hκ => ?_⟩
  set m := ∫ x : Plane, weight ‖x‖ * factor κ x with hm
  have hm1 : A + κ / 4 * B ≤ m := by
    have e : A + κ / 4 * B = ∫ x in Metric.closedBall (0 : Plane) 1,
        (weight ‖x‖ * (1 + κ * ‖x‖ ^ 2 / 4)) := by
      rw [hA, hB, weight_mul_eq, weight_mul_eq, ← integral_const_mul, ← integral_add
        (integrable_weight_mul continuousOn_const)
        ((integrable_weight_mul (by fun_prop)).const_mul _)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only
      ring
    rw [e, hm, weight_mul_eq]
    exact setIntegral_mono_on (integrable_weight_mul (by fun_prop))
      (integrable_weight_mul (continuousOn_factor hκ)) Metric.isClosed_closedBall.measurableSet
      fun x hx => mul_le_mul_of_nonneg_left (le_factor hκ hx) (weight_nonneg _)
  have hmA : A ≤ m := le_trans (le_add_of_nonneg_right (by have := hκ.1; positivity)) hm1
  have hm0 : 0 < m := hA0.trans_le hmA
  have hint : ∫ u : Plane, weight ‖u‖ / m = A / m := by
    rw [integral_div, hA]; simp
  refine ⟨fun u => weight ‖u‖ / m, fun u => div_nonneg (weight_nonneg _) hm0.le, ⟨?_, ?_, ?_⟩,
    ?_, fun h => ?_, fun y v hv hvk => ?_⟩
  · exact contDiff_const.mul (contDiff_weight.div_const _)
  · refine subset_trans (closure_mono fun x hx => ?_) (tsupport_weight.trans
      (Metric.closedBall_subset_ball (by norm_num)))
    refine fun h => hx ?_
    simp only at h
    simp [h]
  · intro j hj x
    have e : (fun u : Plane => (K / A)⁻¹ * (weight ‖u‖ / m)) =
        (A / (K * m)) • fun u : Plane => weight ‖u‖ := by
      funext u; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    rw [one_pow, one_mul, e, iteratedFDeriv_const_smul_apply
      (contDiff_weight.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one (by positivity),
      mul_comm K m]
    exact mul_le_mul hmA (hMK j hj x) (norm_nonneg _) hm0.le
  · rw [hint]; exact (div_le_one hm0).2 hmA
  · rw [hint, mul_div_cancel₀ _ two_ne_zero, div_le_iff₀ hm0, one_sub_mul]
    have h2 : A + B / 8 ≤ m := by nlinarith
    have h3 : (1 - B / (A * 8 + B)) * (A + B / 8) = A := by field_simp; ring
    have h4 : 0 ≤ 1 - B / (A * 8 + B) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  · have key := Bg.CircleMean.proof (Metric.ball y 1) κ v y (3 / 4) weight Metric.isOpen_ball hv hvk
      (Metric.closedBall_subset_ball (by norm_num)) (fun s hs => weight_eq_zero hs.le)
      ((contDiff_weight.continuous.integrable_of_hasCompactSupport
        hasCompactSupport_weight).comp_sub_right y)
    have e2 : ∫ x, weight ‖x - y‖ * ∑' n : ℕ, (κ * ‖x - y‖ ^ 2 / 4) ^ n / (n.factorial : ℝ) ^ 2 =
        m := integral_sub_right_eq_self (fun x => weight ‖x‖ * factor κ x) y
    rw [e2] at key
    calc v y = (∫ x, weight ‖x - y‖ * v x) / m := by rw [key]; field_simp
      _ = _ := by
        rw [← integral_div]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only
        ring

end PlanarDrift.Comparison
