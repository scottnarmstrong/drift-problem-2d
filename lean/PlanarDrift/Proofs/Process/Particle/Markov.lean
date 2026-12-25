module

public import PlanarDrift.Statements.Process.Semigroup
public import PlanarDrift.Proofs.Process.Particle.Path

/-! Proof of `Process.MartingaleOfMarkov.Stmt`: laws on paths with the Markov property and the
formula of
Dynkin solve the martingale problem. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarDrift

universe u

namespace Particle

variable {η : ℝ} {β : Plane → Plane} {φ : Plane → ℝ}

theorem measurable_eval_filtration {s t : ℝ≥0} (h : s ≤ t) :
    Measurable[pathFiltration t] fun X : Path => X s := by
  have h1 := Filtration.stronglyAdapted_natural (u := fun t (ω : Path) => ω t)
    (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable) s
  exact h1.measurable.mono (pathFiltration.mono h) le_rfl

private theorem stronglyMeasurable_mart_comp {Z : Type*} [MeasurableSpace Z] (g : Z → Path)
    (t : ℝ≥0) (hg : ∀ s ≤ t, Measurable fun z => g z s) (hφ : IsTest univ φ) (hβ : Measurable β) :
    StronglyMeasurable fun z => mart η β φ t (g z) := by
  have hj : Measurable fun q : Z × ℝ => g q.1 (min q.2.toNNReal t) := by
    have h1 := measurable_uncurry_of_continuous_of_measurable
      (u := fun (v : ℝ) (z : Z) => g z (min v.toNNReal t))
      (fun z => (ContinuousMap.continuous (g z)).comp
        (continuous_real_toNNReal.min continuous_const))
      (fun v => hg _ (min_le_right _ _))
    exact h1.comp measurable_swap
  have h1 : StronglyMeasurable fun q : Z × ℝ => generator η β φ (g q.1 (min q.2.toNNReal t)) :=
    ((measurable_generator hφ.contDiff hβ).comp hj).stronglyMeasurable
  have h2 : StronglyMeasurable fun z =>
      ∫ s in Ioc (0 : ℝ) t, generator η β φ (g z (min s.toNNReal t)) := h1.integral_prod_right
  have h3 : (fun z => mart η β φ t (g z)) = fun z => φ (g z t) -
      ∫ s in Ioc (0 : ℝ) t, generator η β φ (g z (min s.toNNReal t)) := by
    funext z
    rw [mart, intervalIntegral.integral_of_le t.coe_nonneg]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  rw [h3]
  exact (hφ.continuous.comp_stronglyMeasurable (hg t le_rfl).stronglyMeasurable).sub h2

/-- The process of the martingale problem depends on the past only. -/
theorem stronglyMeasurable_mart (hφ : IsTest univ φ) (hβ : Measurable β) (t : ℝ≥0) :
    StronglyMeasurable[pathFiltration t] (mart η β φ t) :=
  @stronglyMeasurable_mart_comp η β φ Path (pathFiltration t) id t
    (fun _ hs => measurable_eval_filtration hs) hφ hβ

/-- The converse of `IsParticle.isFlow`. -/
theorem isParticle_of_isFlow {x : Plane} {Px : Measure Path} [IsProbabilityMeasure Px]
    (hβ : Measurable β) (hβ1 : ∀ x, ‖β x‖ ≤ 1) (h0 : ∀ᵐ X ∂Px, X 0 = x)
    (h : ∀ (s : ℝ≥0) (A : Set Path), MeasurableSet[pathFiltration s] A →
      IsFlow η β ((Px.restrict A).map fun X => X s) (posKernel (Px.restrict A) s)) :
    IsParticle η β x Px := by
  refine ⟨inferInstance, h0, fun φ hφ => ⟨stronglyMeasurable_mart hφ hβ, fun s t hst => ?_⟩⟩
  have hi := integrable_mart (η := η) hφ hβ hβ1 Px
  refine (ae_eq_condExp_of_forall_setIntegral_eq (pathFiltration.le s) (hi t)
    (fun A _ _ => (hi s).integrableOn) (fun A hA _ => ?_)
    (stronglyMeasurable_mart hφ hβ s).aestronglyMeasurable).symm
  obtain ⟨v, rfl⟩ := exists_add_of_le hst
  have h1 := integral_mart_sub (η := η) hφ hβ hβ1 (Px.restrict A) s v
  rw [integral_sub (hi _).integrableOn (hi _).integrableOn, h s A hA φ hφ v] at h1
  change ∫ X in A, mart η β φ s X ∂Px = ∫ X in A, mart η β φ (s + v) X ∂Px
  linarith

end Particle

open Particle in
theorem Process.MartingaleOfMarkov.proof : Process.MartingaleOfMarkov.Stmt.{u} := by
  intro Ω _ b η T P hb hb1 hT hG hP hP0 hPm ω x
  have := hT.isMarkovKernel
  have hβ : Measurable (b ω) := hb.comp measurable_prodMk_left
  refine isParticle_of_isFlow hβ (hb1 ω) (hP0 ω x) fun s A hA φ hφ t => ?_
  set μ := (P (ω, x)).restrict A with hμ
  set ν := μ.map fun X : Path => X s with hν
  have hνf : IsFiniteMeasure ν := by rw [hν]; infer_instance
  let κ : ℝ≥0 → Kernel Plane Plane := fun t => T.comap (fun y => ((ω, t), y)) measurable_prodMk_left
  have hκ : ∀ t, IsMarkovKernel (κ t) := fun t => Kernel.IsMarkovKernel.comap _ _
  have hk : ∀ t, posKernel μ s t = ν.bind (κ t) := by
    intro t
    refine Measure.ext fun B hB => ?_
    have hBm : MeasurableSet {X : Path | X (s + t) ∈ B} := ContinuousMap.measurable_eval _ hB
    rw [posKernel_apply, Measure.map_apply (ContinuousMap.measurable_eval _) hB,
      Measure.bind_apply hB (Kernel.aemeasurable _), hν,
      lintegral_map (Kernel.measurable_coe _ hB) (ContinuousMap.measurable_eval _), hμ,
      Measure.restrict_apply' (pathFiltration.le s _ hA), inter_comm]
    exact hPm ω x s t A B hA hB
  have hint : ∀ (t : ℝ≥0) (f : Plane → ℝ), Measurable f → ∀ C : ℝ, (∀ x, |f x| ≤ C) →
      ∫ y, f y ∂(posKernel μ s t) = ∫ z, ∫ y, f y ∂(T ((ω, t), z)) ∂ν := by
    intro t f hf C hC
    have h1 : Integrable f (posKernel μ s t) := integrable_of_abs_le hf hC
    rw [hk] at h1 ⊢
    rw [integral_bind h1]
    rfl
  obtain ⟨C, hC0, hC⟩ := exists_bound hφ
  obtain ⟨D, hD0, hD⟩ := exists_generator_bound hφ η
  have hgm := measurable_generator (η := η) hφ.contDiff hβ
  rw [hint t φ hφ.continuous.measurable C fun x => (hC x).1]
  simp only [hint _ _ hgm D (hD _ (hb1 ω)), hG φ hφ ω _ t]
  have hG1 : StronglyMeasurable fun p : (Ω × ℝ≥0) × Plane =>
      ∫ y, generator η (b ω) φ y ∂(T p) := hgm.stronglyMeasurable.integral_kernel
  have h2 : Integrable (Function.uncurry fun (v : ℝ) (z : Plane) =>
      ∫ y, generator η (b ω) φ y ∂(T ((ω, v.toNNReal), z)))
      ((volume.restrict (uIoc 0 (t : ℝ))).prod ν) := by
    have : IsFiniteMeasure (volume.restrict (uIoc 0 (t : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ, uIoc]; exact measure_Ioc_lt_top⟩
    refine integrable_of_abs_le (C := D) ?_ fun q => ?_
    · exact hG1.measurable.comp ((measurable_const.prodMk
        (measurable_real_toNNReal.comp measurable_fst)).prodMk measurable_snd)
    · refine (norm_integral_le_of_norm_le_const (C := D)
        (f := generator η (b ω) φ) (.of_forall fun y => hD _ (hb1 ω) y)).trans ?_
      simp
  have h3 : Integrable (fun z => ∫ v in (0 : ℝ)..t,
      ∫ y, generator η (b ω) φ y ∂(T ((ω, v.toNNReal), z))) ν := by
    simp only [intervalIntegral.integral_of_le t.coe_nonneg]
    rw [uIoc_of_le t.coe_nonneg] at h2
    exact h2.integral_prod_right
  rw [integral_add (integrable_test ν hφ) h3, intervalIntegral_integral_swap h2]

end PlanarDrift
