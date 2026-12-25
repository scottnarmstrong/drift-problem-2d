module

public import PlanarDrift.Proofs.Process.Particle.ParticleLaw

/-! Proof of `Process.ParticleUnique.Stmt` from `Process.ResolventLawUnique.Stmt`: the martingale
problem has at
most one solution. The class of events `A` of the past on which two solutions give the same law of
the position is closed under conditions on the position and under the passage to later times. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarDrift

namespace Particle

/-- The two laws agree on the event `A` of the past of `s`, as far as `X_s` is concerned. -/
private def Agree (P P' : Measure Path) (s : ℝ≥0) (A : Set Path) : Prop :=
  MeasurableSet[pathFiltration s] A ∧
    (P.restrict A).map (fun X => X s) = (P'.restrict A).map fun X => X s

private theorem measurableSet_eval {s : ℝ≥0} {B : Set Plane} (hB : MeasurableSet B) :
    MeasurableSet[pathFiltration s] {X : Path | X s ∈ B} := by
  have h := Filtration.stronglyAdapted_natural (u := fun t (ω : Path) => ω t)
    (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable) s
  exact h.measurable hB

variable {η : ℝ} {β : Plane → Plane} {x : Plane} {P P' : Measure Path}

private theorem Agree.advance (hU : Process.ResolventLawUnique.Stmt) (hη : 0 < η)
    (hβ : Measurable β) (hβ1 : ∀ x, ‖β x‖ ≤ 1) (h : IsParticle η β x P)
    (h' : IsParticle η β x P') {s : ℝ≥0} {A : Set Path} (hA : Agree P P' s A) (t : ℝ≥0) :
    Agree P P' (s + t) A := by
  have := h.isProbabilityMeasure
  have := h'.isProbabilityMeasure
  refine ⟨pathFiltration.mono le_self_add _ hA.1, ?_⟩
  have h1 := h.isFlow hβ hβ1 s hA.1
  have h2 := h'.isFlow hβ hβ1 s hA.1
  rw [← hA.2] at h2
  have h3 := h1.unique hβ hβ1 hU hη h2 t
  rwa [posKernel_apply, posKernel_apply] at h3

private theorem Agree.inter {s : ℝ≥0} {A : Set Path}
    (hA : Agree P P' s A) {B : Set Plane} (hB : MeasurableSet B) :
    Agree P P' s ({X | X s ∈ B} ∩ A) := by
  refine ⟨MeasurableSet.inter (measurableSet_eval hB) hA.1, ?_⟩
  have h0 : ∀ C : Set Plane, MeasurableSet C → MeasurableSet {X : Path | X s ∈ C} :=
    fun C hC => ContinuousMap.measurable_eval s hC
  have h1 : ∀ Q : Measure Path, (Q.restrict ({X | X s ∈ B} ∩ A)).map (fun X => X s) =
      ((Q.restrict A).map fun X => X s).restrict B := by
    intro Q
    rw [← Measure.restrict_restrict (h0 B hB)]
    exact (Measure.restrict_map (ContinuousMap.measurable_eval s) hB).symm
  rw [h1, h1, hA.2]

end Particle

open Particle in
theorem Process.ParticleUnique.proof_of (hU : Process.ResolventLawUnique.Stmt) :
    Process.ParticleUnique.Stmt := by
  classical
  intro η β x P P' hη hβ hβ1 h h'
  have := h.isProbabilityMeasure
  have := h'.isProbabilityMeasure
  have h0 : Agree P P' 0 univ := by
    refine ⟨MeasurableSet.univ, ?_⟩
    rw [Measure.restrict_univ, Measure.restrict_univ, map_eval_zero h, map_eval_zero h']
  have key : ∀ (I : Finset ℝ≥0) (B : ℝ≥0 → Set Plane), (∀ t, MeasurableSet (B t)) →
      ∀ s : ℝ≥0, (∀ t ∈ I, t ≤ s) → Agree P P' s (⋂ t ∈ I, {X | X t ∈ B t}) := by
    intro I B hB
    induction I using Finset.induction_on_max with
    | empty =>
      intro s _
      simpa using h0.advance hU hη hβ hβ1 h h' s
    | insert a J hJ ih =>
      intro s hs
      have h1 := (ih a fun t ht => (hJ t ht).le).inter (hB a)
      have h2 := h1.advance hU hη hβ hβ1 h h' (s - a)
      rw [add_tsub_cancel_of_le (hs a (Finset.mem_insert_self _ _))] at h2
      rwa [Finset.set_biInter_insert]
  let m : ℝ≥0 → MeasurableSpace Path := fun t =>
    MeasurableSpace.comap (fun X : Path => X t) inferInstance
  refine ext_of_generate_finite (piiUnionInter (fun t => {A | MeasurableSet[m t] A}) univ) ?_
    (isPiSystem_piiUnionInter _ (fun t => (m t).isPiSystem_measurableSet) _) ?_ (by simp)
  · rw [generateFrom_piiUnionInter_measurableSet m univ,
      ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp [m]
  · rintro A ⟨I, -, f, hf, rfl⟩
    have h1 : ∀ t : ℝ≥0, ∃ B : Set Plane, MeasurableSet B ∧
        (t ∈ I → {X : Path | X t ∈ B} = f t) := by
      intro t
      by_cases ht : t ∈ I
      · obtain ⟨B, hB, hBf⟩ := hf t ht
        exact ⟨B, hB, fun _ => hBf⟩
      · exact ⟨univ, MeasurableSet.univ, fun h => absurd h ht⟩
    choose B hB hBf using h1
    have h2 := (key I B hB (I.sup id) fun t ht => Finset.le_sup (f := id) ht).2
    have h3 : ⋂ t ∈ I, f t = ⋂ t ∈ I, {X : Path | X t ∈ B t} :=
      iInter₂_congr fun t ht => (hBf t ht).symm
    have h4 := congrArg (fun μ => μ univ) h2
    simp only [Measure.map_apply (ContinuousMap.measurable_eval _) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ] at h4
    rw [h3, h4]

end PlanarDrift
