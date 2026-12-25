module

public import PlanarDrift.Statements.Process.Resolvent
public import PlanarDrift.Proofs.Bg.Prob.LaplaceUnique
public import PlanarDrift.Proofs.Process.Particle.Approx
public import PlanarDrift.Proofs.Process.Particle.Laplace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Families `κ t`, `t ≥ 0`, of finite measures on the plane with
`κ_t(φ) = ν(φ) + ∫₀ᵗ κ_s(-𝓛φ) ds` for all test functions `φ`: the laws of the position of the
particle, also on an event of the past. The formula is equivalent to the statement that the averages
over the exponential times are `ν(1+r²𝓛)⁻¹`, for all `r`. So `κ` is determined by `ν`. This is the
common step of `Process.ParticleResolventLaw`, `Process.Dynkin` and `Process.ParticleUnique`
(§1.1, §1.4). -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarDrift.Particle

variable {η : ℝ} {β : Plane → Plane} {ν : Measure Plane} {κ κ' : Kernel ℝ≥0 Plane}

/-- `κ_t(φ) = ν(φ) + ∫₀ᵗ κ_s(-𝓛φ) ds` for all test functions `φ`. -/
@[expose] def IsFlow (η : ℝ) (β : Plane → Plane) (ν : Measure Plane) (κ : Kernel ℝ≥0 Plane) :
    Prop :=
  ∀ φ, IsTest univ φ → ∀ t : ℝ≥0, ∫ y, φ y ∂(κ t) =
    ∫ y, φ y ∂ν + ∫ s in (0 : ℝ)..t, ∫ y, generator η β φ y ∂(κ s.toNNReal)

/-- The average of `κ_t` over the exponential time with mean `r²`. -/
@[expose] noncomputable def expLaw (κ : Kernel ℝ≥0 Plane) (r : ℝ) : Measure Plane :=
  (expMeasure (r ^ 2)⁻¹).bind fun t => κ t.toNNReal

theorem expLaw_eq (κ : Kernel ℝ≥0 Plane) (r : ℝ) :
    expLaw κ r = (expMeasure (r ^ 2)⁻¹).bind (κ.comap Real.toNNReal measurable_real_toNNReal) :=
  rfl

theorem isFiniteMeasure_expLaw [IsFiniteKernel κ] {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure (expLaw κ r) := by
  have := isProbabilityMeasure_expMeasure (r := (r ^ 2)⁻¹) (by positivity)
  rw [expLaw_eq]
  infer_instance

theorem measurable_integral (κ : Kernel ℝ≥0 Plane) {f : Plane → ℝ}
    (hf : Measurable f) : Measurable fun s : ℝ => ∫ y, f y ∂(κ s.toNNReal) := by
  have h : StronglyMeasurable fun s : ℝ≥0 => ∫ y, f y ∂(κ s) :=
    hf.stronglyMeasurable.integral_kernel
  exact h.measurable.comp measurable_real_toNNReal

theorem exists_abs_integral_le (κ : Kernel ℝ≥0 Plane) [IsFiniteKernel κ] {f : Plane → ℝ} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x, |f x| ≤ C) :
    ∃ D : ℝ, ∀ t : ℝ≥0, |∫ y, f y ∂(κ t)| ≤ D := by
  refine ⟨C * κ.bound.toReal, fun t => ?_⟩
  refine (norm_integral_le_of_norm_le_const (C := C) (f := f) (.of_forall fun x => hC x)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC0
  exact ENNReal.toReal_mono κ.bound_ne_top (κ.measure_le_bound t univ)

theorem integral_expLaw [IsFiniteKernel κ] {r : ℝ} (hr : 0 < r) {f : Plane → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ y, f y ∂(expLaw κ r) =
      (r ^ 2)⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-(r ^ 2)⁻¹ * t) * ∫ y, f y ∂(κ t.toNNReal) := by
  have h0 : (0 : ℝ) < (r ^ 2)⁻¹ := by positivity
  have := isProbabilityMeasure_expMeasure h0
  have h1 := isFiniteMeasure_expLaw (κ := κ) hr
  have h2 : Integrable f (expLaw κ r) := integrable_of_abs_le hf hC
  rw [expLaw_eq] at h2 ⊢
  rw [integral_bind h2, integral_expMeasure h0]
  rfl

theorem integral_resolvent {μ : Measure Plane} [IsFiniteMeasure μ] {φ : Plane → ℝ}
    (hφ : IsTest univ φ) (hβ : Measurable β) (hβ1 : ∀ x, ‖β x‖ ≤ 1) (r : ℝ) :
    ∫ y, (φ y - r ^ 2 * generator η β φ y) ∂μ =
      ∫ y, φ y ∂μ - r ^ 2 * ∫ y, generator η β φ y ∂μ := by
  rw [integral_sub (integrable_test μ hφ) ((integrable_generator μ hφ hβ hβ1).const_mul _),
    integral_const_mul]

section
variable [IsFiniteKernel κ] (hβ : Measurable β) (hβ1 : ∀ x, ‖β x‖ ≤ 1)
include hβ hβ1

/-- The Laplace transform of the two sides of the formula of Dynkin. -/
private theorem laplace_dynkin {φ : Plane → ℝ} (hφ : IsTest univ φ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-(r ^ 2)⁻¹ * t) * (∫ y, φ y ∂(κ t.toNNReal) -
      (c + ∫ s in (0 : ℝ)..t, ∫ y, generator η β φ y ∂(κ s.toNNReal)))) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Real.exp (-(r ^ 2)⁻¹ * t) * (∫ y, φ y ∂(κ t.toNNReal) -
      (c + ∫ s in (0 : ℝ)..t, ∫ y, generator η β φ y ∂(κ s.toNNReal))) =
      r ^ 2 * (∫ y, (φ y - r ^ 2 * generator η β φ y) ∂(expLaw κ r) - c) := by
  have h0 : (0 : ℝ) < (r ^ 2)⁻¹ := by positivity
  have hfin := isFiniteMeasure_expLaw (κ := κ) hr
  obtain ⟨C, hC0, hC⟩ := exists_bound hφ
  obtain ⟨D, hD0, hD⟩ := exists_generator_bound hφ η
  have hgm := measurable_generator (η := η) hφ.contDiff hβ
  have hφm := hφ.continuous.measurable
  obtain ⟨C', hC'⟩ := exists_abs_integral_le κ hC0 fun x => (hC x).1
  obtain ⟨D', hD'⟩ := exists_abs_integral_le κ hD0 (hD β hβ1)
  have hm1 := measurable_integral κ hφm
  have hm2 := measurable_integral κ hgm
  have hi1 := integrableOn_exp_mul h0 hm1 fun t => hC' _
  have hi2 : IntegrableOn (fun t : ℝ => Real.exp (-(r ^ 2)⁻¹ * t) * c) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos h0) 0).mul_const c
  have hprim : Continuous fun t : ℝ => ∫ s in (0 : ℝ)..t, ∫ y, generator η β φ y ∂(κ s.toNNReal) :=
    intervalIntegral.continuous_primitive (fun a b =>
      (intervalIntegrable_const (c := D')).mono_fun hm2.aestronglyMeasurable
        (.of_forall fun t => (hD' _).trans (le_abs_self _))) 0
  have hi3 : IntegrableOn (fun t : ℝ => Real.exp (-(r ^ 2)⁻¹ * t) *
      ∫ s in (0 : ℝ)..t, ∫ y, generator η β φ y ∂(κ s.toNNReal)) (Ioi 0) := by
    have h3 : IntegrableOn (fun t : ℝ => D' * (t * Real.exp (-(r ^ 2)⁻¹ * t))) (Ioi 0) := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) one_pos h0
      have h4 := Integrable.const_mul this D'
      simp only [Real.rpow_one] at h4
      exact h4
    refine Integrable.mono' h3 (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
    have h4 : ‖∫ s in (0 : ℝ)..t, ∫ y, generator η β φ y ∂(κ s.toNNReal)‖ ≤ D' * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => hD' _
    rw [sub_zero, abs_of_pos ht] at h4
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc _ ≤ Real.exp (-(r ^ 2)⁻¹ * t) * (D' * t) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_nonneg _)
      _ = _ := by ring
  have he : ∀ t : ℝ, Real.exp (-(r ^ 2)⁻¹ * t) * (∫ y, φ y ∂(κ t.toNNReal) -
      (c + ∫ s in (0 : ℝ)..t, ∫ y, generator η β φ y ∂(κ s.toNNReal))) =
      Real.exp (-(r ^ 2)⁻¹ * t) * ∫ y, φ y ∂(κ t.toNNReal) -
      (Real.exp (-(r ^ 2)⁻¹ * t) * c + Real.exp (-(r ^ 2)⁻¹ * t) *
        ∫ s in (0 : ℝ)..t, ∫ y, generator η β φ y ∂(κ s.toNNReal)) := fun t => by ring
  have hi23 : IntegrableOn (fun t : ℝ => Real.exp (-(r ^ 2)⁻¹ * t) * c +
      Real.exp (-(r ^ 2)⁻¹ * t) *
        ∫ s in (0 : ℝ)..t, ∫ y, generator η β φ y ∂(κ s.toNNReal)) (Ioi 0) := hi2.add hi3
  simp only [he]
  refine ⟨hi1.sub hi23, ?_⟩
  rw [integral_sub hi1 hi23, integral_add hi2 hi3, laplace_primitive h0 hm2 fun t => hD' _,
    integral_mul_const, integral_exp_neg h0, integral_resolvent hφ hβ hβ1,
    integral_expLaw hr hφm fun x => (hC x).1, integral_expLaw hr hgm (hD β hβ1), inv_inv]
  field_simp
  ring

theorem continuous_primitive_generator {φ : Plane → ℝ} (hφ : IsTest univ φ) :
    Continuous fun t : ℝ => ∫ s in (0 : ℝ)..t, ∫ y, generator η β φ y ∂(κ s.toNNReal) := by
  obtain ⟨D, hD0, hD⟩ := exists_generator_bound hφ η
  obtain ⟨D', hD'⟩ := exists_abs_integral_le κ hD0 (hD β hβ1)
  exact intervalIntegral.continuous_primitive (fun a b =>
    (intervalIntegrable_const (c := D')).mono_fun
      (measurable_integral κ (measurable_generator hφ.contDiff hβ)).aestronglyMeasurable
      (.of_forall fun t => (hD' _).trans (le_abs_self _))) 0

/-- The averages over the exponential times of a flow are the resolvents. -/
theorem IsFlow.isResolventLaw (h : IsFlow η β ν κ) {r : ℝ} (hr : 0 < r) :
    IsResolventLaw η r β ν (expLaw κ r) := by
  refine ⟨isFiniteMeasure_expLaw hr, fun φ hφ => ?_⟩
  have h1 := (laplace_dynkin (κ := κ) (η := η) hβ hβ1 hφ (∫ y, φ y ∂ν) hr).2
  rw [setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht => by
    have h2 := h φ hφ t.toNNReal
    rw [Real.coe_toNNReal t (le_of_lt ht)] at h2
    simp only [h2, sub_self, mul_zero], integral_zero] at h1
  have h3 : r ^ 2 ≠ 0 := by positivity
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left h3)

/-- The formula of Dynkin from the resolvents, for a family which is weakly continuous. -/
theorem isFlow_of_isResolventLaw (h : ∀ r, 0 < r → IsResolventLaw η r β ν (expLaw κ r))
    (hc : ∀ φ, IsTest univ φ → Continuous fun t : ℝ≥0 => ∫ y, φ y ∂(κ t)) : IsFlow η β ν κ := by
  intro φ hφ t
  set g : ℝ → ℝ := fun t => ∫ y, φ y ∂(κ t.toNNReal) -
      (∫ y, φ y ∂ν + ∫ s in (0 : ℝ)..t, ∫ y, generator η β φ y ∂(κ s.toNNReal)) with hg
  have h1 : ∀ lam : ℝ, 0 < lam → ∃ r, 0 < r ∧ (r ^ 2)⁻¹ = lam := fun lam hl =>
    ⟨(√lam)⁻¹, by positivity, by rw [inv_pow, Real.sq_sqrt hl.le, inv_inv]⟩
  have hgc : Continuous g := ((hc φ hφ).comp continuous_real_toNNReal).sub
    (continuous_const.add (continuous_primitive_generator hβ hβ1 hφ))
  have h2 := (Bg.LaplaceUnique.proof g 1 (by
      have := (laplace_dynkin (κ := κ) (η := η) hβ hβ1 hφ (∫ y, φ y ∂ν) one_pos).1
      simpa using this) fun lam hlam => by
      obtain ⟨r, hr, rfl⟩ := h1 lam (one_pos.trans_le hlam)
      rw [(laplace_dynkin (κ := κ) (η := η) hβ hβ1 hφ (∫ y, φ y ∂ν) hr).2, (h r hr).eq φ hφ,
        sub_self, mul_zero]).2 (fun t _ => hgc.continuousWithinAt) t t.2
  have h3 := sub_eq_zero.1 h2
  rwa [Real.toNNReal_coe] at h3

/-- A flow is determined by its initial measure. -/
theorem IsFlow.unique [IsFiniteKernel κ'] (hU : Process.ResolventLawUnique.Stmt) (hη : 0 < η)
    [IsFiniteMeasure ν] (h : IsFlow η β ν κ) (h' : IsFlow η β ν κ') (t : ℝ≥0) : κ t = κ' t := by
  have hE : ∀ r, 0 < r → expLaw κ r = expLaw κ' r := fun r hr =>
    hU η r β ν _ _ hη hr hβ hβ1 inferInstance (h.isResolventLaw hβ hβ1 hr)
      (h'.isResolventLaw hβ hβ1 hr)
  refine ext_of_test fun φ hφ => ?_
  obtain ⟨C, hC0, hC⟩ := exists_bound hφ
  have hφm := hφ.continuous.measurable
  have hc : ∀ (κ : Kernel ℝ≥0 Plane) [IsFiniteKernel κ], IsFlow η β ν κ →
      Continuous fun t : ℝ≥0 => ∫ y, φ y ∂(κ t) := fun κ _ h => by
    simp only [h φ hφ]
    exact continuous_const.add
      ((continuous_primitive_generator hβ hβ1 hφ).comp NNReal.continuous_coe)
  obtain ⟨C₁, hC₁⟩ := exists_abs_integral_le κ hC0 fun x => (hC x).1
  obtain ⟨C₂, hC₂⟩ := exists_abs_integral_le κ' hC0 fun x => (hC x).1
  have hi1 : ∀ lam : ℝ, 0 < lam → _ := fun lam hl =>
    integrableOn_exp_mul hl (measurable_integral κ hφm) fun t => hC₁ _
  have hi2 : ∀ lam : ℝ, 0 < lam → _ := fun lam hl =>
    integrableOn_exp_mul hl (measurable_integral κ' hφm) fun t => hC₂ _
  set g : ℝ → ℝ := fun t => ∫ y, φ y ∂(κ t.toNNReal) - ∫ y, φ y ∂(κ' t.toNNReal) with hg
  have hgc : Continuous g := ((hc κ h).comp continuous_real_toNNReal).sub
    ((hc κ' h').comp continuous_real_toNNReal)
  have h2 := (Bg.LaplaceUnique.proof g 1 (by
      simp only [hg, mul_sub]
      exact (hi1 1 one_pos).sub (hi2 1 one_pos)) fun lam hlam => by
      have hl := one_pos.trans_le hlam
      have hr : (0 : ℝ) < (√lam)⁻¹ := by positivity
      have e : ((√lam)⁻¹ ^ 2)⁻¹ = lam := by rw [inv_pow, Real.sq_sqrt hl.le, inv_inv]
      have h3 := congrArg (fun m => ∫ y, φ y ∂m) (hE _ hr)
      simp only [integral_expLaw hr hφm fun x => (hC x).1, e] at h3
      simp only [hg, mul_sub]
      rw [integral_sub (hi1 lam hl) (hi2 lam hl), mul_left_cancel₀ hl.ne' h3,
        sub_self]).2 (fun t _ => hgc.continuousWithinAt) t t.2
  have h3 := sub_eq_zero.1 h2
  rwa [Real.toNNReal_coe] at h3

end

end PlanarDrift.Particle
