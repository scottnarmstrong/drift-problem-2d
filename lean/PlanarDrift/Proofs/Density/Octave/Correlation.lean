module

public import PlanarDrift.Proofs.Density.Octave.ExpInt
public import PlanarDrift.Proofs.Density.Octave.Moments
public import PlanarDrift.Proofs.Density.Octave.Ring
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! The integral `∫ γ̂ |φ̂|²` of Step 3 of the proof of Lemma 9.2, §9.1, in physical
variables: it is `∫∫ φ(p) φ(q) γ(q-p) dp dq`. If the integral of `γ` is zero and its second moments
are `-2 q |ξ|²`, then this number is `q ∫ |∇φ|²` up to a term with the third moment of `|γ|`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensOctave

lemma measurePreserving_shear_left : MeasurePreserving
    (fun r : Plane × Plane => (r.1 + r.2, r.2)) volume volume := by
  have h1 : MeasurePreserving (Prod.swap : Plane × Plane → Plane × Plane) volume volume :=
    Measure.measurePreserving_swap
  have h2 : MeasurePreserving (fun r : Plane × Plane => (r.1, r.1 + r.2)) volume volume :=
    measurePreserving_prod_add (volume : Measure Plane) (volume : Measure Plane)
  have h3 := h1.comp (h2.comp h1)
  have e : (fun r : Plane × Plane => (r.1 + r.2, r.2)) =
      Prod.swap ∘ (fun r : Plane × Plane => (r.1, r.1 + r.2)) ∘ Prod.swap := by
    funext r
    simp [add_comm]
  rw [e]
  exact h3

/-- Integrals of `f(p+z) w(z)`. -/
lemma integral_shear {f w : Plane → ℝ} (hf : Integrable f) (hw : Integrable w) :
    Integrable (fun r : Plane × Plane => f (r.1 + r.2) * w r.2) ∧
      ∫ r : Plane × Plane, f (r.1 + r.2) * w r.2 = (∫ x, f x) * ∫ z, w z := by
  have h := measurePreserving_shear_left
  have hi : Integrable fun r : Plane × Plane => f r.1 * w r.2 := hf.mul_prod hw
  refine ⟨h.integrable_comp_of_integrable hi, ?_⟩
  have h2 := integral_map (μ := (volume : Measure (Plane × Plane))) h.measurable.aemeasurable
    (f := fun r : Plane × Plane => f r.1 * w r.2) (by rw [h.map_eq]; exact hi.aestronglyMeasurable)
  rw [h.map_eq] at h2
  rw [← h2, Measure.volume_eq_prod, integral_prod_mul]

lemma integrable_of_ball {f : Plane → ℝ} {ρ : ℝ} (hf : Continuous f)
    (h0 : ∀ y, ρ < ‖y‖ → f y = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (.of_support_subset_isCompact
    (isCompact_closedBall (0 : Plane) ρ) fun y hy => by
      rw [mem_closedBall_zero_iff]
      by_contra h
      exact hy (h0 y (not_le.1 h)))

section

variable {φ γ : Plane → ℝ} {ρ q : ℝ} {A : ℕ → ℝ}

lemma quadratic_part (hφ : Bump φ ρ A) (hγm : Measurable γ) (hγ : Integrable γ)
    (h2 : ∀ ξ : Plane, ∫ z, ⟪ξ, z⟫ ^ 2 * γ z = -2 * (q * ‖ξ‖ ^ 2))
    (h3 : Integrable fun z => ‖z‖ ^ 3 * |γ z|) :
    Integrable (fun r : Plane × Plane => ⟪∇ φ r.1, r.2⟫ ^ 2 * γ r.2) ∧
      ∫ r : Plane × Plane, ⟪∇ φ r.1, r.2⟫ ^ 2 * γ r.2 = -2 * (q * ∫ p, ‖∇ φ p‖ ^ 2) := by
  have hcg := hφ.continuous_grad
  have ig2 : Integrable fun p => ‖∇ φ p‖ ^ 2 :=
    integrable_of_ball (hcg.norm.pow 2) fun y hy => by
      rw [hφ.grad_zero_of y hy, norm_zero, zero_pow two_ne_zero]
  have hw2 : Integrable fun z => ‖z‖ ^ 2 * |γ z| := by
    refine (hγ.abs.add h3).mono' ((by fun_prop : Continuous fun z : Plane => ‖z‖ ^ 2).measurable.mul
      (continuous_abs.measurable.comp hγm)).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h : ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 3 := by
      rcases le_total ‖z‖ 1 with h | h
      · nlinarith [pow_le_one₀ (n := 2) (norm_nonneg z) h, (by positivity : 0 ≤ ‖z‖ ^ 3)]
      · nlinarith [pow_le_pow_right₀ h (show 2 ≤ 3 by norm_num)]
    calc _ ≤ (1 + ‖z‖ ^ 3) * |γ z| := by gcongr
      _ = _ := by simp only [Pi.add_apply]; ring
  have v1 : Integrable fun r : Plane × Plane => ⟪∇ φ r.1, r.2⟫ ^ 2 * γ r.2 := by
    have h : Integrable fun r : Plane × Plane => ‖∇ φ r.1‖ ^ 2 * (‖r.2‖ ^ 2 * |γ r.2|) :=
      ig2.mul_prod hw2
    refine h.mono' ((((hcg.comp continuous_fst).inner continuous_snd).pow 2).measurable.mul
      (hγm.comp measurable_snd)).aestronglyMeasurable (.of_forall fun r => ?_)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc, ← mul_pow]
    gcongr
    exact abs_real_inner_le_norm _ _
  have v2 : ∫ r : Plane × Plane, ⟪∇ φ r.1, r.2⟫ ^ 2 * γ r.2 = -2 * (q * ∫ p, ‖∇ φ p‖ ^ 2) := by
    rw [Measure.volume_eq_prod, integral_prod _ v1]
    simp only [h2]
    rw [integral_const_mul, integral_const_mul]
  exact ⟨v1, v2⟩

/-- The error of the expansion of `φ(p+z) - φ(p)`. -/
lemma abs_error_le (hφ : Bump φ ρ A) (hρ : 0 ≤ ρ) (h3 : Integrable fun z => ‖z‖ ^ 3 * |γ z|) :
    |∫ r : Plane × Plane, ((φ (r.1 + r.2) - φ r.1) ^ 2 - ⟪∇ φ r.1, r.2⟫ ^ 2) * γ r.2| ≤
      2 * A 1 * A 2 * (Real.pi * ρ ^ 2 * (∫ z, ‖z‖ ^ 3 * |γ z|) +
        Real.pi * ρ ^ 2 * ∫ z, ‖z‖ ^ 3 * |γ z|) := by
  have hA1 : 0 ≤ A 1 := (norm_nonneg _).trans (hφ.grad_le 0)
  have hA2 : 0 ≤ A 2 := by
    have h := (norm_nonneg _).trans (hφ.grad_sub_le (EuclideanSpace.single 0 1) 0)
    rw [sub_zero, PiLp.norm_single, norm_one, mul_one] at h
    exact h
  set B := closedBall (0 : Plane) ρ
  have iB : Integrable (B.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have vB : ∫ p, B.indicator (fun _ => (1 : ℝ)) p = Real.pi * ρ ^ 2 := by
    rw [integral_indicator_const _ measurableSet_closedBall, volume_real_closedBall _ hρ,
      smul_eq_mul, mul_one]
  obtain ⟨w1, w2⟩ := integral_shear iB h3
  have w3 : Integrable fun r : Plane × Plane =>
      B.indicator (fun _ => (1 : ℝ)) r.1 * (‖r.2‖ ^ 3 * |γ r.2|) := iB.mul_prod h3
  have w4 : ∫ r : Plane × Plane, B.indicator (fun _ => (1 : ℝ)) r.1 * (‖r.2‖ ^ 3 * |γ r.2|) =
      Real.pi * ρ ^ 2 * ∫ z, ‖z‖ ^ 3 * |γ z| := by
    rw [Measure.volume_eq_prod, integral_prod_mul (B.indicator fun _ => (1 : ℝ))
      (fun z => ‖z‖ ^ 3 * |γ z|), vB]
  rw [vB] at w2
  have a1 (x z : Plane) : |φ (x + z) - φ x| ≤ A 1 * ‖z‖ := by
    have h := norm_sub_le_of_fderiv hφ.test.differentiable
      (fun y => by rw [← Basic.norm_gradient_eq]; exact hφ.grad_le y) (x + z) x
    simpa using h
  have key (r : Plane × Plane) :
      |((φ (r.1 + r.2) - φ r.1) ^ 2 - ⟪∇ φ r.1, r.2⟫ ^ 2) * γ r.2| ≤
        2 * A 1 * A 2 * (B.indicator (fun _ => (1 : ℝ)) (r.1 + r.2) * (‖r.2‖ ^ 3 * |γ r.2|) +
          B.indicator (fun _ => (1 : ℝ)) r.1 * (‖r.2‖ ^ 3 * |γ r.2|)) := by
    obtain ⟨x, z⟩ := r
    simp only
    have hI (y : Plane) : 0 ≤ B.indicator (fun _ => (1 : ℝ)) y :=
      indicator_nonneg (fun _ _ => zero_le_one) y
    have hmain : |((φ (x + z) - φ x) ^ 2 - ⟪∇ φ x, z⟫ ^ 2) * γ z| ≤
        2 * A 1 * A 2 * (‖z‖ ^ 3 * |γ z|) := by
      have b1 := a1 x z
      have b2 : |⟪∇ φ x, z⟫| ≤ A 1 * ‖z‖ :=
        (abs_real_inner_le_norm _ _).trans (by gcongr; exact hφ.grad_le x)
      have b3 := hφ.taylor x z
      have b4 : (φ (x + z) - φ x) ^ 2 - ⟪∇ φ x, z⟫ ^ 2 =
          (φ (x + z) - φ x - ⟪∇ φ x, z⟫) * ((φ (x + z) - φ x) + ⟪∇ φ x, z⟫) := by ring
      rw [abs_mul, b4, abs_mul]
      calc _ ≤ A 2 * ‖z‖ ^ 2 * (A 1 * ‖z‖ + A 1 * ‖z‖) * |γ z| := by
            gcongr
            exact (abs_add_le _ _).trans (add_le_add b1 b2)
        _ = _ := by ring
    have hw : 0 ≤ ‖z‖ ^ 3 * |γ z| := by positivity
    have hAA : 0 ≤ 2 * A 1 * A 2 := by positivity
    by_cases h1 : x ∈ B
    · refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hAA)
      rw [indicator_of_mem h1, one_mul]
      exact le_add_of_nonneg_left (mul_nonneg (hI _) hw)
    by_cases h4 : x + z ∈ B
    · refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hAA)
      rw [indicator_of_mem h4, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg (hI _) hw)
    have h5 : ρ < ‖x‖ := by simpa [B] using h1
    have h6 : ρ < ‖x + z‖ := by simpa [B] using h4
    rw [hφ.zero_of _ h5, hφ.zero_of _ h6, hφ.grad_zero_of _ h5, indicator_of_notMem h1,
      indicator_of_notMem h4]
    simp
  have g1 := (w1.add w3).const_mul (2 * A 1 * A 2)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le g1 (.of_forall key)).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add w1 w3, w2, w4]

/-- The correlation of `φ` against `γ`, §9.1. -/
lemma correlation_le (hφ : Bump φ ρ A) (hρ : 0 ≤ ρ)
    (hγm : Measurable γ) (hγ : Integrable γ) (h0 : ∫ z, γ z = 0)
    (h2 : ∀ ξ : Plane, ∫ z, ⟪ξ, z⟫ ^ 2 * γ z = -2 * (q * ‖ξ‖ ^ 2))
    (h3 : Integrable fun z => ‖z‖ ^ 3 * |γ z|) :
    ∫ r : Plane × Plane, φ r.1 * φ r.2 * γ (r.2 - r.1) ≤
      q * (∫ p, ‖∇ φ p‖ ^ 2) + 2 * A 1 * A 2 * (Real.pi * ρ ^ 2) * ∫ z, ‖z‖ ^ 3 * |γ z| := by
  have hc := hφ.test.continuous
  have iφ : Integrable φ := hc.integrable_of_hasCompactSupport hφ.test.compact
  have iφ2 : Integrable fun p => φ p ^ 2 :=
    integrable_of_ball (hc.pow 2) fun y hy => by rw [hφ.zero_of y hy, zero_pow two_ne_zero]
  -- the variables `p` and `z = q - p`
  have hT : MeasurePreserving (fun r : Plane × Plane => (r.1, r.1 + r.2)) volume volume :=
    measurePreserving_prod_add (volume : Measure Plane) (volume : Measure Plane)
  have e1 : ∫ r : Plane × Plane, φ r.1 * φ r.2 * γ (r.2 - r.1) =
      ∫ r : Plane × Plane, φ r.1 * φ (r.1 + r.2) * γ r.2 := by
    have hm : Measurable fun r : Plane × Plane => φ r.1 * φ r.2 * γ (r.2 - r.1) :=
      ((hc.measurable.comp measurable_fst).mul (hc.measurable.comp measurable_snd)).mul
        (hγm.comp (measurable_snd.sub measurable_fst))
    have h := integral_map (μ := (volume : Measure (Plane × Plane))) hT.measurable.aemeasurable
      hm.aestronglyMeasurable
    rw [hT.map_eq] at h
    rw [h]
    simp only [add_sub_cancel_left]
  obtain ⟨s1, s2⟩ := integral_shear iφ2 hγ
  have t1 : Integrable fun r : Plane × Plane => φ r.1 ^ 2 * γ r.2 := iφ2.mul_prod hγ
  have t2 : ∫ r : Plane × Plane, φ r.1 ^ 2 * γ r.2 = 0 := by
    rw [Measure.volume_eq_prod, integral_prod_mul (fun p => φ p ^ 2), h0, mul_zero]
  rw [h0, mul_zero] at s2
  have u1 : Integrable fun r : Plane × Plane => φ r.1 * φ (r.1 + r.2) * γ r.2 := by
    have h : Integrable fun r : Plane × Plane => φ r.1 * γ r.2 := iφ.mul_prod hγ
    refine (h.bdd_mul (c := A 0) (f := fun r : Plane × Plane => φ (r.1 + r.2))
      (hc.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
      (.of_forall fun r => hφ.abs_le _)).congr (.of_forall fun r => ?_)
    ring
  obtain ⟨v1, v2⟩ := quadratic_part hφ hγm hγ h2 h3
  have n1 := abs_error_le hφ hρ h3
  -- the algebra
  have x1 : Integrable fun r : Plane × Plane =>
      φ (r.1 + r.2) ^ 2 * γ r.2 + φ r.1 ^ 2 * γ r.2 := s1.add t1
  have x2 : Integrable fun r : Plane × Plane => φ (r.1 + r.2) ^ 2 * γ r.2 + φ r.1 ^ 2 * γ r.2 -
      ⟪∇ φ r.1, r.2⟫ ^ 2 * γ r.2 := x1.sub v1
  have e2 : ∫ r : Plane × Plane, ((φ (r.1 + r.2) - φ r.1) ^ 2 - ⟪∇ φ r.1, r.2⟫ ^ 2) * γ r.2 =
      2 * (q * ∫ p, ‖∇ φ p‖ ^ 2) -
        2 * ∫ r : Plane × Plane, φ r.1 * φ (r.1 + r.2) * γ r.2 := by
    have e3 (r : Plane × Plane) : ((φ (r.1 + r.2) - φ r.1) ^ 2 - ⟪∇ φ r.1, r.2⟫ ^ 2) * γ r.2 =
        φ (r.1 + r.2) ^ 2 * γ r.2 + φ r.1 ^ 2 * γ r.2 - ⟪∇ φ r.1, r.2⟫ ^ 2 * γ r.2 -
          2 * (φ r.1 * φ (r.1 + r.2) * γ r.2) := by ring
    simp only [e3]
    rw [integral_sub x2 (u1.const_mul 2), integral_sub x1 v1, integral_add s1 t1, s2, t2, v2,
      integral_const_mul]
    ring
  rw [e2] at n1
  rw [e1]
  have := (abs_le.1 n1).1
  linarith

end

end PlanarDrift.DensOctave
