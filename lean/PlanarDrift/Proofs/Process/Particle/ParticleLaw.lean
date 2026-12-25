module

public import PlanarDrift.Statements.Process.Particle
public import PlanarDrift.Proofs.Process.Particle.Path

/-! Proof of `Process.ParticleResolventLaw.Stmt`: the
law of `X_{T_r}` is `δ_x(1+r²𝓛)⁻¹` in the sense of test functions. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PlanarDrift

theorem Particle.map_eval_zero {η : ℝ} {β : Plane → Plane} {x : Plane} {Px : Measure Path}
    (h : IsParticle η β x Px) : (Px.map fun X => X 0) = Measure.dirac x := by
  have := h.isProbabilityMeasure
  rw [Measure.map_congr (g := fun _ => x) h.start, Measure.map_const, measure_univ, one_smul]

theorem Particle.map_position (Px : Measure Path) [IsProbabilityMeasure Px] {r : ℝ} (hr : 0 < r) :
    (pathTimeLaw Px r).map position = Particle.expLaw (Particle.posKernel Px 0) r := by
  have := isProbabilityMeasure_expMeasure (r := (r ^ 2)⁻¹) (by positivity)
  have hpos : Measurable position := Particle.measurable_eval_uncurry.comp
    ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  refine Measure.ext fun B hB => ?_
  rw [Particle.expLaw_eq, Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.map_apply hpos hB, pathTimeLaw, Measure.prod_apply_symm (hpos hB)]
  refine lintegral_congr fun t => ?_
  rw [Kernel.comap_apply, Particle.posKernel_apply,
    Measure.map_apply (ContinuousMap.measurable_eval _) hB, zero_add]
  rfl

theorem Process.ParticleResolventLaw.proof : Process.ParticleResolventLaw.Stmt := by
  intro η r β x Px hr hβ hβ1 h
  have := h.isProbabilityMeasure
  rw [Particle.map_position Px hr]
  have h1 := h.isFlow hβ hβ1 0 (A := univ) MeasurableSet.univ
  rw [Measure.restrict_univ, Particle.map_eval_zero h] at h1
  exact h1.isResolventLaw hβ hβ1 hr

end PlanarDrift
