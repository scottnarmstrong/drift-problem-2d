module

public import PlanarDrift.Statements.Process.Semigroup
public import PlanarDrift.Proofs.Process.Particle.Flow

/-! Proof of `Process.Dynkin.Stmt`: the formula of Dynkin from the resolvents at all lengths. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ZeroAtInfty

namespace PlanarDrift

universe u

theorem Particle.measurable_time {Ω : Type u} [MeasurableSpace Ω] (ω : Ω) (x : Plane) :
    Measurable fun t : ℝ≥0 => ((ω, t), x) :=
  measurable_prodMk_left.prodMk measurable_const

theorem Process.Dynkin.proof : Process.Dynkin.Stmt.{u} := by
  intro Ω _ b η T hb hb1 hT hR hc φ hφ ω x t
  have := hT.isMarkovKernel
  have hβ : Measurable (b ω) := hb.comp measurable_prodMk_left
  let κ : Kernel ℝ≥0 Plane := T.comap (fun t => ((ω, t), x)) (Particle.measurable_time ω x)
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.comap _ _
  have h : Particle.IsFlow η (b ω) (Measure.dirac x) κ :=
    Particle.isFlow_of_isResolventLaw hβ (hb1 ω) (fun r hr => hR r hr ω x) fun ψ hψ =>
      hc ω x ⟨⟨ψ, hψ.continuous⟩, hψ.compact.is_zero_at_infty⟩
  have h1 := h φ hφ t
  rwa [integral_dirac] at h1

end PlanarDrift
