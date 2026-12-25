-- Adapted from an unpublished Lean project of S. Armstrong.
module

public import PlanarDrift.Defs.Sobolev

/-! Local smooth versions of a function are glued, for `Bg.InteriorDerivatives` (§6.5). -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift.Harmonic

/-- Local smooth versions of a function give one smooth version. -/
theorem exists_contDiffOn_of_local {U : Set Plane} {u : Plane → ℝ}
    (h : ∀ x ∈ U, ∃ s : Set Plane, IsOpen s ∧ x ∈ s ∧ s ⊆ U ∧
      ∃ w : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ w =ᵐ[volume.restrict s] u) :
    ∃ v : Plane → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v U ∧ v =ᵐ[volume.restrict U] u := by
  classical
  choose s hs hxs hsU w hw hwu using h
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : U => s x.1 x.2)
    fun x => hs _ _
  have hcover : U ⊆ ⋃ x ∈ T, s x.1 x.2 := by
    rw [hTU]
    exact fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxs x hx⟩
  set v : Plane → ℝ := fun y =>
    if h : ∃ x : U, x ∈ T ∧ y ∈ s x.1 x.2 then w h.choose.1 h.choose.2 y else 0 with hv
  have hvw : ∀ x : U, x ∈ T → EqOn v (w x.1 x.2) (s x.1 x.2) := by
    intro x hxT y hy
    have hex : ∃ x : U, x ∈ T ∧ y ∈ s x.1 x.2 := ⟨x, hxT, hy⟩
    simp only [hv, dite_eq_left hex]
    set x' := hex.choose with hx'
    have hy' : y ∈ s x'.1 x'.2 := hex.choose_spec.2
    have hae : w x'.1 x'.2 =ᵐ[volume.restrict (s x'.1 x'.2 ∩ s x.1 x.2)] w x.1 x.2 := by
      have h1 : w x'.1 x'.2 =ᵐ[volume.restrict (s x'.1 x'.2 ∩ s x.1 x.2)] u :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left (hwu x'.1 x'.2)
      have h2 : w x.1 x.2 =ᵐ[volume.restrict (s x'.1 x'.2 ∩ s x.1 x.2)] u :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hwu x.1 x.2)
      exact h1.trans h2.symm
    exact Measure.eqOn_open_of_ae_eq hae ((hs _ _).inter (hs _ _))
      (hw _ _).continuous.continuousOn (hw _ _).continuous.continuousOn ⟨hy', hy⟩
  refine ⟨v, fun y hy => ?_, ?_⟩
  · obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.mp (hcover hy)
    refine ((hw x.1 x.2).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    exact eventually_of_mem ((hs _ _).mem_nhds hyx) (hvw x hxT)
  · refine ae_restrict_of_ae_restrict_of_subset hcover ?_
    refine (ae_restrict_biUnion_iff _ hT _).mpr fun x hxT => ?_
    filter_upwards [hwu x.1 x.2, ae_restrict_mem (hs x.1 x.2).measurableSet] with y h1 h2
    rw [hvw x hxT h2, h1]

end PlanarDrift.Harmonic
