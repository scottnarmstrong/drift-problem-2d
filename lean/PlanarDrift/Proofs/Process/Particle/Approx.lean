module

public import PlanarDrift.Proofs.Process.Particle.Generator
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Test functions are dense in `L¹` of a finite measure on the plane, with a bound of the
supremum. So finite measures are determined by the integrals of test functions. Used for
`Process.ResolventLawUnique` (§1.4). -/

public section

open MeasureTheory Set Filter Topology Metric

namespace PlanarDrift.Particle

/-- Approximation of a bounded measurable function by bounded test functions. -/
theorem exists_test_approx (m : Measure Plane) [IsFiniteMeasure m] {h : Plane → ℝ}
    (hm : Measurable h) (h1 : ∀ x, |h x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, IsTest univ g ∧ (∀ x, |g x| ≤ 2) ∧ ∫ x, |h x - g x| ∂m ≤ ε := by
  obtain ⟨g₀, hc, hle, hcont, hint⟩ :=
    (integrable_of_abs_le (μ := m) hm h1).exists_hasCompactSupport_integral_sub_le (half_pos hε)
  set c : ℝ → ℝ := fun t => max (-1) (min 1 t) with hcdef
  have hc1 : ∀ t, |c t| ≤ 1 := fun t => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num)
    (min_le_left _ _)⟩
  have hc2 : ∀ s t, |s| ≤ 1 → |s - c t| ≤ |s - t| := by
    intro s t hs
    have hs' : c s = s := by
      rw [hcdef]
      simp only [min_eq_right (abs_le.1 hs).2, max_eq_right (abs_le.1 hs).1]
    calc |s - c t| = |c s - c t| := by rw [hs']
      _ ≤ |min 1 s - min 1 t| := (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
      _ ≤ |s - t| := (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
  have hgc : Continuous fun x => c (g₀ x) := by fun_prop
  have hgs : HasCompactSupport fun x => c (g₀ x) := hc.comp_left (g := c) (by simp [hcdef])
  set M : ℝ := m.real univ with hM
  set δ : ℝ := min 1 (ε / 2 / (M + 1)) with hδ
  have hM0 : 0 ≤ M := measureReal_nonneg
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨ρ, hρ, hρδ⟩ := Metric.uniformContinuous_iff.1
    (hgs.uniformContinuous_of_continuous hgc) δ hδ0
  obtain ⟨g, hg, hgb⟩ := hgc.exists_contDiff_dist_le_of_forall_mem_ball_dist_le hρ
  have hd : ∀ x, |g x - c (g₀ x)| ≤ δ := fun x => hgb x δ fun y hy => (hρδ hy).le
  have hsupp : HasCompactSupport g := by
    refine HasCompactSupport.intro (hgs.isCompact.cthickening (r := ρ)) fun x hx => ?_
    have h0 : ∀ y ∈ ball x ρ, c (g₀ y) = 0 := fun y hy => by
      by_contra h'
      refine hx (mem_cthickening_of_dist_le x y ρ _ (subset_tsupport _ h') ?_)
      rw [dist_comm]; exact (mem_ball.1 hy).le
    have h2 := hgb x 0 fun y hy => by rw [h0 y hy, h0 x (mem_ball_self hρ), dist_self]
    rw [dist_le_zero.1 h2, h0 x (mem_ball_self hρ)]
  have ht : IsTest univ g := ⟨hg, hsupp, subset_univ _⟩
  refine ⟨g, ht, fun x => ?_, ?_⟩
  · have := hd x
    have h3 := hc1 (g₀ x)
    have h4 : δ ≤ 1 := min_le_left _ _
    calc |g x| = |(g x - c (g₀ x)) + c (g₀ x)| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ 2 := by linarith
  · have hi : Integrable (fun x => ‖h x - g₀ x‖) m :=
      ((integrable_of_abs_le hm h1).sub hint).norm
    have hi2 : Integrable (fun x => |h x - g x|) m :=
      ((integrable_of_abs_le hm h1).sub (integrable_test m ht)).abs
    calc ∫ x, |h x - g x| ∂m ≤ ∫ x, (‖h x - g₀ x‖ + δ) ∂m := by
          refine integral_mono hi2 (hi.add (integrable_const _)) fun x => ?_
          have e : h x - g x = (h x - c (g₀ x)) - (g x - c (g₀ x)) := by ring
          change |h x - g x| ≤ |h x - g₀ x| + δ
          rw [e]
          exact (abs_sub _ _).trans (add_le_add (hc2 _ _ (h1 x)) (hd x))
      _ = ∫ x, ‖h x - g₀ x‖ ∂m + M * δ := by
          rw [integral_add hi (integrable_const _), integral_const, smul_eq_mul]
      _ ≤ ε / 2 + ε / 2 := by
          refine add_le_add hle ?_
          calc M * δ ≤ (M + 1) * (ε / 2 / (M + 1)) :=
                mul_le_mul (by linarith) (min_le_right _ _) hδ0.le (by positivity)
            _ = ε / 2 := by field_simp
      _ = ε := by ring

/-- If two finite measures almost agree on bounded functions, they are equal. -/
theorem ext_of_bounded {μ μ' : Measure Plane} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (h : ∀ f : Plane → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → ∫ x, f x ∂μ = ∫ x, f x ∂μ') :
    μ = μ' := by
  refine Measure.ext fun s hs => ?_
  have h1 := h (s.indicator fun _ => 1) (measurable_const.indicator hs) fun x => by
    by_cases hx : x ∈ s <;> simp [hx]
  rw [integral_indicator_const _ hs, integral_indicator_const _ hs, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one] at h1
  exact (measureReal_eq_measureReal_iff).1 h1

/-- The integrals of two measures differ by little if the functions do. -/
theorem abs_integral_sub_le (μ : Measure Plane) {f g : Plane → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ ∫ x, |f x - g x| ∂μ := by
  rw [← integral_sub hf hg]
  exact abs_integral_le_integral_abs

/-- Finite measures are determined by the integrals of test functions. -/
theorem ext_of_test {μ μ' : Measure Plane} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (h : ∀ f, IsTest univ f → ∫ x, f x ∂μ = ∫ x, f x ∂μ') : μ = μ' := by
  refine ext_of_bounded fun f hf hf1 => ?_
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨g, hg, _, hgε⟩ := exists_test_approx (μ + μ') hf hf1 hε
  have hi : ∀ (ν : Measure Plane) [IsFiniteMeasure ν], Integrable (fun x => |f x - g x|) ν :=
    fun ν _ => ((integrable_of_abs_le hf hf1).sub (integrable_test ν hg)).abs
  rw [integral_add_measure (hi _) (hi _)] at hgε
  have h1 := abs_integral_sub_le μ (integrable_of_abs_le hf hf1) (integrable_test μ hg)
  have h2 := abs_integral_sub_le μ' (integrable_of_abs_le hf hf1) (integrable_test μ' hg)
  rw [h g hg] at h1
  rw [Real.dist_eq]
  have h3 := abs_sub_le (∫ x, f x ∂μ) (∫ x, g x ∂μ') (∫ x, f x ∂μ')
  rw [abs_sub_comm (∫ x, g x ∂μ')] at h3
  linarith

end PlanarDrift.Particle
