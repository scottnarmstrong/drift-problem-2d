module

public import PlanarDrift.Statements.Bg.ProbIndep
import PlanarDrift.Proofs.Bg.Prob.Generic

/-! Proof of `PlanarDrift.Bg.SeparatedIndep.Stmt`, node `b.finite.independence` (§1.1): from the
independence of the information in two sets at distance at least one to that of any family of
such sets. The induction is `Prob.iIndep_of_pairwise_sep`; here the family of σ-algebras on open
sets is extended to all sets through the interior. -/

public section

open MeasureTheory ProbabilityTheory TopologicalSpace

namespace PlanarDrift

theorem Bg.SeparatedIndep.proof : Bg.SeparatedIndep.Stmt := by
  intro Ω ι _ P _ F hmono hP2 V hV
  set G : Set Plane → MeasurableSpace Ω := fun S => F ⟨interior S, isOpen_interior⟩ with hG
  set Sep : Set Plane → Set Plane → Prop := fun S T => ∀ x ∈ S, ∀ y ∈ T, 1 ≤ dist x y with hSep
  have hGV : ∀ i, G (V i) = F (V i) := fun i =>
    congrArg F (Opens.ext (V i).isOpen.interior_eq)
  have hGm : ∀ S T, S ⊆ T → G S ≤ G T := fun S T h => hmono _ _ (interior_mono h)
  have hGi : ∀ S T, Sep S T → Indep (G S) (G T) P := fun S T h =>
    hP2 _ _ fun x hx y hy => h x (interior_subset hx) y (interior_subset hy)
  have hu : ∀ (S : Set Plane) (W : ι → Set Plane) (s : Finset ι),
      s.Nonempty → (∀ i ∈ s, Sep S (W i)) → Sep S (⋃ i ∈ s, W i) := by
    intro S W s _ h x hx y hy
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 hy
    exact h i hi x hx y hyi
  have hW : Pairwise fun i j => Sep (V i) (V j) := fun i j hij => hV i j hij
  refine ⟨?_, fun β _ Y hY => ?_⟩
  · have h := Prob.iIndep_of_pairwise_sep P G Sep hGm hGi hu (fun i => (V i : Set Plane)) hW
    simpa only [hGV] using h
  · exact Prob.iIndepFun_of_pairwise_sep P G Sep hGm hGi hu (fun i => (V i : Set Plane)) hW
      (fun i => by rw [hGV i]; exact hY i)

end PlanarDrift
