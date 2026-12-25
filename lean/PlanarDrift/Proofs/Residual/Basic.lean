module

public import PlanarDrift.Defs.Gauge
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! The divergence and the curl of a field of class `C¹` are continuous. Used in Sections 11 and 13.
-/

public section

namespace PlanarDrift.Comparison

lemma continuous_divergence {φ : Plane → Plane} (h : ContDiff ℝ 1 φ) :
    Continuous (divergence φ) := by
  have := h.continuous_fderiv one_ne_zero
  unfold divergence
  fun_prop

lemma continuous_curl {φ : Plane → Plane} (h : ContDiff ℝ 1 φ) : Continuous (curl φ) := by
  have := h.continuous_fderiv one_ne_zero
  unfold curl
  fun_prop

end PlanarDrift.Comparison
