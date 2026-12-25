module

public import PlanarDrift.Proofs.Process.Particle.Flow

/-! Proof of `Process.ResolventC0.Stmt` from `Process.ResolventLaw.Stmt` and
`Process.ResolventLawUnique.Stmt`: the
resolvent equation, and the bound of the mass far from the starting point by a cutoff function. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace PlanarDrift

namespace Particle

variable {η r : ℝ} {β : Plane → Plane} {φ : Plane → ℝ}

/-- `(1+r²𝓛)⁻¹` inverts `1+r²𝓛` on the right: the integral with respect to a mixture. -/
theorem integral_bind_resolvent {μ : Measure Plane} [IsFiniteMeasure μ] {R : Kernel Plane Plane}
    [IsMarkovKernel R] (hR : ∀ x, IsResolventLaw η r β (Measure.dirac x) (R x))
    (hφ : IsTest univ φ) (hβ : Measurable β) (hβ1 : ∀ x, ‖β x‖ ≤ 1) :
    ∫ y, (φ y - r ^ 2 * generator η β φ y) ∂(μ.bind R) = ∫ y, φ y ∂μ := by
  have hi : Integrable (fun y => φ y - r ^ 2 * generator η β φ y) (μ.bind R) :=
    (integrable_test _ hφ).sub ((integrable_generator _ hφ hβ hβ1).const_mul _)
  rw [integral_bind hi]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [(hR x).eq φ hφ, integral_dirac]

/-- The mass far from the starting point. -/
theorem exists_tail_bound (η : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : Plane → Plane) (r : ℝ) (x : Plane)
    (μ : Measure Plane) (g : Plane → ℝ) (B ε ρ : ℝ), IsProbabilityMeasure μ → Measurable β →
    (∀ x, ‖β x‖ ≤ 1) → IsResolventLaw η r β (Measure.dirac x) μ → Measurable g → 0 ≤ ε →
    (∀ y, |g y| ≤ B) → 0 < ρ → (∀ y, dist y x ≤ 2 * ρ → |g y| ≤ ε) →
    |∫ y, g y ∂μ| ≤ ε + B * (r ^ 2 * (C * (ρ⁻¹ ^ 2 + ρ⁻¹))) := by
  obtain ⟨χ, hχ, h01, h1, h2⟩ := exists_cutoff
  obtain ⟨C, hC, hb⟩ := exists_generator_affine_bound hχ η
  refine ⟨C, hC, fun β r x μ g B ε ρ _ hβ hβ1 hμ hg hε hB hρ hgε => ?_⟩
  set f : Plane → ℝ := fun y => χ (ρ⁻¹ • (y - x)) with hf
  have hft : IsTest univ f := isTest_comp hχ x (inv_ne_zero hρ.ne')
  have hgb : ∀ y, |generator η β f y| ≤ C * (ρ⁻¹ ^ 2 + ρ⁻¹) := fun y => by
    have := hb β hβ1 x ρ⁻¹ y
    rwa [abs_of_pos (inv_pos.2 hρ)] at this
  have hfx : f x = 1 := by simp [hf, h1]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have h3 := hμ.eq f hft
  rw [integral_resolvent hft hβ hβ1, integral_dirac, hfx] at h3
  have h4 : |∫ y, generator η β f y ∂μ| ≤ C * (ρ⁻¹ ^ 2 + ρ⁻¹) := by
    refine (norm_integral_le_of_norm_le_const (f := generator η β f) (.of_forall hgb)).trans ?_
    simp
  have h5 : 1 - ∫ y, f y ∂μ ≤ r ^ 2 * (C * (ρ⁻¹ ^ 2 + ρ⁻¹)) := by
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h4) (sq_nonneg r)
    linarith
  have hif := integrable_test μ hft
  have hpt : ∀ y, |g y| ≤ ε + B * (1 - f y) := by
    intro y
    rcases le_total (dist y x) (2 * ρ) with h | h
    · have := mul_nonneg hB0 (sub_nonneg.2 (h01 (ρ⁻¹ • (y - x))).2)
      linarith [hgε y h]
    · have h6 : f y = 0 := h2 _ (by
        rw [norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (inv_pos.2 hρ).le, ← div_eq_inv_mul,
          le_div_iff₀ hρ]
        exact h)
      rw [h6]; linarith [hB y]
  have hi1 : Integrable (fun y => 1 - f y) μ := (integrable_const _).sub hif
  calc |∫ y, g y ∂μ| ≤ ∫ y, |g y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, (ε + B * (1 - f y)) ∂μ := integral_mono (integrable_of_abs_le hg hB).abs
        ((integrable_const _).add (hi1.const_mul _)) hpt
    _ = ε + B * (1 - ∫ y, f y ∂μ) := by
        rw [integral_add (integrable_const _) (hi1.const_mul _),
          integral_const_mul, integral_sub (integrable_const _) hif]
        simp
    _ ≤ _ := by gcongr

end Particle

open Particle in
theorem Process.ResolventC0.proof_of (hR : Process.ResolventLaw.Stmt)
    (hU : Process.ResolventLawUnique.Stmt) : Process.ResolventC0.Stmt := by
  intro η β hη hβ hβ1
  obtain ⟨C, hC0, hC⟩ := exists_tail_bound η
  have hR' := fun r hr => hR η r β hη hr hβ hβ1
  have hbd : ∀ (f : C₀(Plane, ℝ)) (y : Plane), |f y| ≤ ‖f‖ := fun f y =>
    f.toBCF.norm_coe_le_norm y
  refine ⟨fun r s hs hsr x => ?_, fun r hr f => ?_, fun f => ?_⟩
  · have hr := hs.trans_le hsr
    let R : Kernel Plane Plane := ⟨resolventLaw η β r, (hR' r hr).1⟩
    have hRm : IsMarkovKernel R := ⟨fun x => ((hR' r hr).2.1 x).1⟩
    have := ((hR' s hs).2.1 x).1
    set a : ℝ := s ^ 2 / r ^ 2 with ha
    have ha0 : 0 ≤ a := by positivity
    have ha1 : 0 ≤ 1 - a := sub_nonneg.2 ((div_le_one (by positivity)).2
      (pow_le_pow_left₀ hs.le hsr 2))
    have hf2 : IsFiniteMeasure ((resolventLaw η β s x).bind R) := inferInstance
    refine hU η r β (Measure.dirac x) _ _ hη hr hβ hβ1 inferInstance ((hR' r hr).2.1 x).2 ?_
    change IsResolventLaw η r β (Measure.dirac x) (ENNReal.ofReal a • resolventLaw η β s x +
      ENNReal.ofReal (1 - a) • (resolventLaw η β s x).bind R)
    have hfa : IsFiniteMeasure (ENNReal.ofReal a • resolventLaw η β s x) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    have hfb : IsFiniteMeasure (ENNReal.ofReal (1 - a) • (resolventLaw η β s x).bind R) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    refine ⟨inferInstance, fun φ hφ => ?_⟩
    have hi : ∀ (m : Measure Plane) [IsFiniteMeasure m],
        Integrable (fun y => φ y - r ^ 2 * generator η β φ y) m := fun m _ =>
      (integrable_test _ hφ).sub ((integrable_generator _ hφ hβ hβ1).const_mul _)
    rw [integral_add_measure (hi _) (hi _), integral_smul_measure, integral_smul_measure,
      integral_bind_resolvent (fun x => ((hR' r hr).2.1 x).2) hφ hβ hβ1,
      ← ((hR' s hs).2.1 x).2.eq φ hφ, integral_resolvent hφ hβ hβ1, integral_resolvent hφ hβ hβ1,
      ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal ha1, smul_eq_mul, smul_eq_mul, ha]
    field_simp
    ring
  · rw [Metric.tendsto_nhds]
    intro ε hε
    set B := ‖f‖ with hB
    -- a radius with a small tail
    have hlim : Tendsto (fun ρ : ℝ => B * (r ^ 2 * (C * (ρ⁻¹ ^ 2 + ρ⁻¹)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun ρ : ℝ => ρ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have h2 := (((h1.pow 2).add h1).const_mul C).const_mul (r ^ 2) |>.const_mul B
      simpa using h2
    obtain ⟨ρ, hρ1, hρ⟩ := ((hlim.eventually (gt_mem_nhds (half_pos hε))).and
      (eventually_gt_atTop 0)).exists
    have h3 : ∀ᶠ y in cocompact Plane, |f y| < ε / 2 := by
      have := (Metric.tendsto_nhds.1 (zero_at_infty f)) (ε / 2) (half_pos hε)
      simpa [Real.dist_eq] using this
    rw [← Metric.cobounded_eq_cocompact] at h3 ⊢
    obtain ⟨N, -, hN⟩ := (hasBasis_cobounded_norm (E := Plane)).eventually_iff.1 h3
    refine (hasBasis_cobounded_norm (E := Plane)).eventually_iff.2
      ⟨N + 2 * ρ, trivial, fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero]
    refine (hC β r x _ f B (ε / 2) ρ ((hR' r hr).2.1 x).1 hβ hβ1 ((hR' r hr).2.1 x).2
      f.continuous.measurable (half_pos hε).le (hbd f) hρ fun y hy => (hN ?_).le).trans_lt
        (by linarith)
    have h4 : ‖x‖ ≤ ‖y‖ + dist y x := by
      rw [dist_comm, dist_eq_norm]
      calc ‖x‖ = ‖y + (x - y)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have h5 : N + 2 * ρ ≤ ‖x‖ := hx
    change N ≤ ‖y‖
    linarith
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.1
      (ZeroAtInftyContinuousMap.uniformContinuous f) (ε / 2) (half_pos hε)
    set B := 2 * ‖f‖ with hB
    set ρ := δ / 4 with hρd
    have hρ : 0 < ρ := by positivity
    have hlim : Tendsto (fun r : ℝ => B * (r ^ 2 * (C * (ρ⁻¹ ^ 2 + ρ⁻¹)))) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun r : ℝ => B * (r ^ 2 * (C * (ρ⁻¹ ^ 2 + ρ⁻¹))) := by fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε)), self_mem_nhdsWithin] with r h1 hr x
    have := ((hR' r hr).2.1 x).1
    have h2 := hC β r x _ (fun y => f y - f x) B (ε / 2) ρ this hβ hβ1 ((hR' r hr).2.1 x).2
      (f.continuous.measurable.sub_const _) (half_pos hε).le
      (fun y => (abs_sub _ _).trans (by linarith [hbd f y, hbd f x])) hρ fun y hy => by
        have := hfδ (a := y) (b := x) (by linarith)
        rw [Real.dist_eq] at this
        exact this.le
    have hif : Integrable (fun y => f y) (resolventLaw η β r x) :=
      integrable_of_abs_le f.continuous.measurable (hbd f)
    rw [integral_sub hif (integrable_const _),
      integral_const, probReal_univ, one_smul, abs_sub_comm] at h2
    rw [Real.dist_eq]
    linarith

end PlanarDrift
