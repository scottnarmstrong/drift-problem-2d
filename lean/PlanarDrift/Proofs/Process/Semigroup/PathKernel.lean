module

public import PlanarDrift.Statements.Bg.ProbSemigroup
import PlanarDrift.Proofs.Process.Semigroup.PathCore
import PlanarDrift.Proofs.Process.Semigroup.TruncMetric

/-! Proof of `Bg.PathKernel.Stmt`: Kolmogorov's construction in the
plane with the metric `min(|y-x|, 1)`. No bound of the constant `M` in the parameter is needed: the
library asks for the regularity of the paths separately for each parameter. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace PlanarDrift

/-- The σ-algebra of the path up to time `s` is that of the library. -/
private theorem pathFiltration_le_canonical (s : ℝ≥0) :
    pathFiltration s ≤ MarkovProcess.ContinuousPath.canonicalFiltration (alpha := Plane) s :=
  iSup₂_le fun r hr => le_iSup_of_le (⟨r, hr⟩ : Set.Iic s) le_rfl

/-- `b.pathkernel`: Kolmogorov's construction, with a parameter. -/
theorem Bg.PathKernel.proof : Bg.PathKernel.Stmt := by
  intro Θ _ T hT hC0 hmom
  obtain ⟨P, hP, hstart, hmarkov⟩ := @Semigroup.exists_pathKernel Θ _ Plane Semigroup.truncMetric
    (inferInstanceAs (CompleteSpace Plane)) _ (inferInstanceAs (BorelSpace Plane))
    (inferInstanceAs (SecondCountableTopology Plane)) _
    (inferInstanceAs (LocallyCompactSpace Plane)) T hT.isMarkovKernel hT.zero hT.add hC0
    (fun ϑ => by
      obtain ⟨M, hM⟩ := hmom ϑ
      refine ⟨M, fun h x => ?_⟩
      simp only [Semigroup.edist_truncMetric]
      exact hM h x)
  exact ⟨P, hP, hstart, fun ϑ x s t A B hA hB =>
    hmarkov ϑ x s t A B (pathFiltration_le_canonical s A hA) hB⟩

end PlanarDrift
