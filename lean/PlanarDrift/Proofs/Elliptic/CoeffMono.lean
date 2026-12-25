module

public import PlanarDrift.Defs.Coarse

/-! The coefficients of an equation, restricted to a smaller set. Used in Sections 6, 8 and 12. -/

public section

open MeasureTheory Set

namespace PlanarDrift

theorem IsCoeff.mono {U V : Set Plane} {ρ k : Plane → ℝ} (h : IsCoeff U ρ k) (hV : V ⊆ U) :
    IsCoeff V ρ k where
  aestronglyMeasurable_rho := h.aestronglyMeasurable_rho.mono_set hV
  aestronglyMeasurable_k := h.aestronglyMeasurable_k.mono_set hV
  bounds := by
    obtain ⟨M, hM, hb⟩ := h.bounds
    exact ⟨M, hM, ae_restrict_of_ae_restrict_of_subset hV hb⟩

end PlanarDrift
