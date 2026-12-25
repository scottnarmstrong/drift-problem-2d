module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The coupling `g_r` of (1.7), §1.4, which Theorem B and all sections of the proof use. -/

@[expose] public section

namespace PlanarDrift

/-- The coupling `g_r = (g₀⁻¹ + log r)⁻¹` of (1.7), §1.4, for `r ≥ 1`. -/
noncomputable def idealCoupling (g₀ r : ℝ) : ℝ := (g₀⁻¹ + Real.log r)⁻¹

end PlanarDrift
