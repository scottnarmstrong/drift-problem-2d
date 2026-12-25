module

public import PlanarDrift.Defs.Particle

/-! The metric `min(|y-x|, 1)` on the plane, with the same uniform structure. Used for
`Bg.PathKernel.Stmt`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Uniformity

namespace PlanarDrift.Semigroup

/-- The plane with the distance `min(|y-x|, 1)`; the uniform structure is the usual one,
definitionally. This is not an instance. -/
@[expose, implicit_reducible] noncomputable def truncMetric : MetricSpace Plane where
  dist x y := min (dist x y) 1
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    have h := dist_triangle x y z
    have h1 : 0 ≤ dist x y := dist_nonneg
    have h2 : 0 ≤ dist y z := dist_nonneg
    rcases min_cases (dist x y) 1 with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases min_cases (dist y z) 1 with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    rw [h3, h4]
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  eq_of_dist_eq_zero {x y} h := by
    rcases min_cases (dist x y) 1 with ⟨h3, _⟩ | ⟨h3, _⟩
    · exact dist_eq_zero.1 (h3 ▸ h)
    · exact absurd (h3 ▸ h) one_ne_zero
  toUniformSpace := inferInstance
  uniformity_dist := by
    refine le_antisymm (le_iInf₂ fun ε hε => le_principal_iff.2 ?_) fun s hs => ?_
    · exact mem_of_superset (Metric.dist_mem_uniformity hε)
        fun p hp => show min (dist p.1 p.2) 1 < ε from
          (min_le_left _ _).trans_lt (show dist p.1 p.2 < ε from hp)
    · obtain ⟨ε, hε, h⟩ := Metric.mem_uniformity_dist.1 hs
      refine mem_iInf_of_mem (min ε 1) (mem_iInf_of_mem (lt_min hε one_pos) ?_)
      refine mem_principal.2 fun p hp => h ?_
      obtain ⟨h1, h2⟩ := lt_min_iff.1 (show min (dist p.1 p.2) 1 < min ε 1 from hp)
      have h3 : dist p.1 p.2 < 1 := (min_lt_iff.1 h2).resolve_right (lt_irrefl _)
      rwa [min_eq_left h3.le] at h1

theorem edist_truncMetric (x y : Plane) :
    @edist Plane truncMetric.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist x y =
      min (edist x y) 1 := by
  rw [@edist_dist Plane truncMetric.toPseudoMetricSpace x y, edist_dist x y]
  change ENNReal.ofReal (min (dist x y) 1) = _
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]

end PlanarDrift.Semigroup
