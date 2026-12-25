module

public import PlanarDrift.Proofs.Process.Particle.Flow

/-! Laws on continuous paths: the law of the position at the time `s+t` on an event `A`, as a kernel
in `t`, and the martingale of the martingale problem (§1.1). For a finite measure `P` on the
paths and `A` in the σ-algebra at the time `s` the laws of `X_{s+t}` on `A` are a flow in the sense
of `Particle.IsFlow` if and only if the process of the martingale problem has increments with
integral zero on `A`. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarDrift.Particle

variable {η : ℝ} {β : Plane → Plane} {φ : Plane → ℝ}

theorem measurable_eval_uncurry : Measurable fun q : ℝ≥0 × Path => q.2 q.1 := by
  have h : Continuous fun q : Path × ℝ≥0 => q.1 q.2 := ContinuousEval.continuous_eval
  exact h.measurable.comp measurable_swap

/-- The law of `X_{s+t}` for the finite measure `μ` on the paths, as a kernel in `t`. -/
noncomputable def posKernel (μ : Measure Path) (s : ℝ≥0) : Kernel ℝ≥0 Plane :=
  ((Kernel.id : Kernel ℝ≥0 ℝ≥0) ×ₖ Kernel.const ℝ≥0 μ).map fun q => q.2 (s + q.1)

private theorem measurable_shifted (s : ℝ≥0) : Measurable fun q : ℝ≥0 × Path => q.2 (s + q.1) :=
  measurable_eval_uncurry.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)

instance (μ : Measure Path) [IsFiniteMeasure μ] (s : ℝ≥0) : IsFiniteKernel (posKernel μ s) := by
  unfold posKernel
  infer_instance

theorem posKernel_apply (μ : Measure Path) [IsFiniteMeasure μ] (s t : ℝ≥0) :
    posKernel μ s t = μ.map fun X => X (s + t) := by
  rw [posKernel, Kernel.map_apply _ (measurable_shifted s), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (measurable_shifted s)
      measurable_prodMk_left]
  rfl

theorem integral_posKernel (μ : Measure Path) [IsFiniteMeasure μ] (s t : ℝ≥0) {f : Plane → ℝ}
    (hf : Measurable f) : ∫ y, f y ∂(posKernel μ s t) = ∫ X, f (X (s + t)) ∂μ := by
  rw [posKernel_apply]
  exact integral_map (ContinuousMap.measurable_eval _).aemeasurable hf.aestronglyMeasurable

/-- The process of the martingale problem. -/
@[expose] noncomputable def mart (η : ℝ) (β : Plane → Plane) (φ : Plane → ℝ) (t : ℝ≥0) (X : Path) :
    ℝ := φ (X t) - ∫ s in (0 : ℝ)..t, generator η β φ (X s.toNNReal)

section
variable (hφ : IsTest univ φ) (hβ : Measurable β) (hβ1 : ∀ x, ‖β x‖ ≤ 1)
include hφ hβ hβ1

theorem intervalIntegrable_generator (X : Path) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => generator η β φ (X s.toNNReal)) volume a b := by
  obtain ⟨D, hD0, hD⟩ := exists_generator_bound hφ η
  have h1 : Measurable fun s : ℝ => generator η β φ (X s.toNNReal) :=
    (measurable_generator hφ.contDiff hβ).comp
      (X.continuous.measurable.comp measurable_real_toNNReal)
  exact (intervalIntegrable_const (c := D)).mono_fun h1.aestronglyMeasurable
    (.of_forall fun s => (hD β hβ1 _).trans (le_abs_self _))

/-- The increment of the process of the martingale problem. -/
theorem mart_sub (s t : ℝ≥0) (X : Path) : mart η β φ (s + t) X - mart η β φ s X =
    φ (X (s + t)) - φ (X s) - ∫ v in (0 : ℝ)..t, generator η β φ (X (s + v.toNNReal)) := by
  have hi := intervalIntegrable_generator (η := η) hφ hβ hβ1 X
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s (s + t))
  have h2 : ∫ v in (0 : ℝ)..t, generator η β φ (X (s + v.toNNReal)) =
      ∫ v in (s : ℝ)..(s + t), generator η β φ (X v.toNNReal) := by
    have h3 := intervalIntegral.integral_comp_add_left (a := 0) (b := (t : ℝ))
      (fun v : ℝ => generator η β φ (X v.toNNReal)) (s : ℝ)
    rw [add_zero] at h3
    rw [← h3]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le t.coe_nonneg] at hv
    simp only [Real.toNNReal_add s.coe_nonneg hv.1, Real.toNNReal_coe]
  unfold mart
  rw [h2, NNReal.coe_add, ← h1]
  ring

private theorem integrable_generator_prod (μ : Measure Path) [IsFiniteMeasure μ] (s t : ℝ≥0) :
    Integrable (fun q : ℝ × Path => generator η β φ (q.2 (s + q.1.toNNReal)))
      ((volume.restrict (uIoc 0 (t : ℝ))).prod μ) := by
  obtain ⟨D, hD0, hD⟩ := exists_generator_bound hφ η
  have : IsFiniteMeasure (volume.restrict (uIoc 0 (t : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, uIoc]; exact measure_Ioc_lt_top⟩
  refine integrable_of_abs_le ?_ fun q => hD β hβ1 _
  exact (measurable_generator hφ.contDiff hβ).comp ((measurable_shifted s).comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))

/-- The integral of an increment of the process of the martingale problem. -/
theorem integral_mart_sub (μ : Measure Path) [IsFiniteMeasure μ] (s t : ℝ≥0) :
    ∫ X, (mart η β φ (s + t) X - mart η β φ s X) ∂μ =
      ∫ y, φ y ∂(posKernel μ s t) - ∫ y, φ y ∂(μ.map fun X => X s) -
        ∫ v in (0 : ℝ)..t, ∫ y, generator η β φ y ∂(posKernel μ s v.toNNReal) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound hφ
  have hφm := hφ.continuous.measurable
  have hgm := measurable_generator (η := η) hφ.contDiff hβ
  have he : ∀ t : ℝ≥0, Integrable (fun X : Path => φ (X t)) μ := fun t =>
    integrable_of_abs_le (hφm.comp (ContinuousMap.measurable_eval t)) fun X => (hC _).1
  have h2 := integrable_generator_prod (η := η) hφ hβ hβ1 μ s t
  have h3 : Integrable (fun X : Path =>
      ∫ v in (0 : ℝ)..t, generator η β φ (X (s + v.toNNReal))) μ := by
    simp only [intervalIntegral.integral_of_le t.coe_nonneg]
    rw [uIoc_of_le t.coe_nonneg] at h2
    exact h2.integral_prod_right
  have h4 : Integrable (fun X : Path => φ (X (s + t)) - φ (X s)) μ := (he _).sub (he _)
  simp only [mart_sub hφ hβ hβ1]
  rw [integral_sub h4 h3, integral_sub (he _) (he _), integral_posKernel μ s t hφm,
    integral_map (ContinuousMap.measurable_eval _).aemeasurable hφm.aestronglyMeasurable]
  simp only [integral_posKernel μ s _ hgm, intervalIntegral.integral_of_le t.coe_nonneg]
  rw [uIoc_of_le t.coe_nonneg] at h2
  exact congrArg _ (integral_integral_swap (f := fun (v : ℝ) (X : Path) =>
    generator η β φ (X (s + v.toNNReal))) h2).symm

omit hβ1 in
theorem measurable_mart (t : ℝ≥0) : Measurable (mart η β φ t) := by
  have h1 : StronglyMeasurable fun q : Path × ℝ => generator η β φ (q.1 q.2.toNNReal) :=
    ((measurable_generator hφ.contDiff hβ).comp (measurable_eval_uncurry.comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))).stronglyMeasurable
  have h2 : Measurable fun X : Path => ∫ s in (0 : ℝ)..t, generator η β φ (X s.toNNReal) := by
    simp only [intervalIntegral.integral_of_le t.coe_nonneg]
    exact h1.integral_prod_right.measurable
  exact (hφ.continuous.measurable.comp (ContinuousMap.measurable_eval t)).sub h2

omit hβ in
theorem exists_mart_bound (t : ℝ≥0) : ∃ C : ℝ, ∀ X, |mart η β φ t X| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound hφ
  obtain ⟨D, hD0, hD⟩ := exists_generator_bound hφ η
  refine ⟨C + D * |(t : ℝ) - 0|, fun X => (abs_sub _ _).trans (add_le_add (hC _).1 ?_)⟩
  exact intervalIntegral.norm_integral_le_of_norm_le_const (C := D)
    (f := fun s : ℝ => generator η β φ (X s.toNNReal)) fun s _ => hD β hβ1 _

theorem integrable_mart (μ : Measure Path) [IsFiniteMeasure μ] (t : ℝ≥0) :
    Integrable (mart η β φ t) μ := by
  obtain ⟨C, hC⟩ := exists_mart_bound (η := η) hφ hβ1 t
  exact integrable_of_abs_le (measurable_mart hφ hβ t) hC

end

/-- The laws of the position on an event of the past are a flow. -/
theorem _root_.PlanarDrift.IsParticle.isFlow {x : Plane} {Px : Measure Path} (hβ : Measurable β)
    (hβ1 : ∀ x, ‖β x‖ ≤ 1) (h : IsParticle η β x Px) (s : ℝ≥0) {A : Set Path}
    (hA : MeasurableSet[pathFiltration s] A) :
    IsFlow η β ((Px.restrict A).map fun X => X s) (posKernel (Px.restrict A) s) := by
  intro φ hφ t
  have := h.isProbabilityMeasure
  have h1 : ∫ X in A, mart η β φ s X ∂Px = ∫ X in A, mart η β φ (s + t) X ∂Px :=
    (h.martingale φ hφ).setIntegral_eq le_self_add hA
  have h2 := integral_mart_sub (η := η) hφ hβ hβ1 (Px.restrict A) s t
  rw [integral_sub (integrable_mart hφ hβ hβ1 _ _) (integrable_mart hφ hβ hβ1 _ _), ← h1,
    sub_self] at h2
  linarith

end PlanarDrift.Particle
