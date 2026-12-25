module

public import PlanarDrift.Statements.Bg.ProbExp
import Mathlib.Analysis.Convex.Integral

/-! Proof of `PlanarDrift.Bg.ExpJensen.Stmt`, node `b.holder.exp` (§9.2): Jensen's
inequality for an average in the exponent, and Tonelli's theorem. -/

public section

open MeasureTheory
open scoped ENNReal

namespace PlanarDrift

/-- Jensen's inequality for the exponential, the right side being an integral with values in
`[0,∞]`. -/
private theorem ofReal_exp_integral_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {f : Y → ℝ} (hf : Integrable f ν) :
    ENNReal.ofReal (Real.exp (∫ y, f y ∂ν)) ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (f y)) ∂ν := by
  by_cases htop : ∫⁻ y, ENNReal.ofReal (Real.exp (f y)) ∂ν = ∞
  · rw [htop]
    exact le_top
  have hpos : 0 ≤ᵐ[ν] fun y => Real.exp (f y) :=
    Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hexp : Integrable (fun y => Real.exp (f y)) ν :=
    (lintegral_ofReal_ne_top_iff_integrable
      (Real.continuous_exp.comp_aestronglyMeasurable hf.1) hpos).1 htop
  rw [← ofReal_integral_eq_lintegral_ofReal hexp hpos]
  exact ENNReal.ofReal_le_ofReal <| convexOn_exp.map_integral_le
    Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hf hexp

theorem Bg.ExpJensen.proof : Bg.ExpJensen.Stmt := by
  intro Ω Y _ _ P _ ν _ D hD hint
  have hm : Measurable (Function.uncurry fun ω y => ENNReal.ofReal (Real.exp (D ω y))) :=
    hD.exp.ennreal_ofReal
  rw [← lintegral_lintegral_swap hm.aemeasurable]
  exact lintegral_mono_ae (hint.mono fun ω hω => ofReal_exp_integral_le hω)

end PlanarDrift
