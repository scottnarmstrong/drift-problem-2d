-- The proof of `Bg.ExpHolder.proof` is adapted from drift-lean,
-- IsotropicDrift/Foundations/ProbIndep/HolderExp.lean (`integral_exp_sum_le_prod`), Apache 2.0.
module

public import PlanarDrift.Statements.Bg.ProbExp

/-! Proof of `PlanarDrift.Bg.ExpHolder.Stmt`, node `b.holder.exp`: Hölder's inequality for the
exponential of a sum (§9.2, §9.3), for integrals with values in `[0,∞]`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace PlanarDrift

theorem Bg.ExpHolder.proof : Bg.ExpHolder.Stmt := by
  intro Ω ι _ P _ s X w hX hw hsum
  set f : ι → Ω → ℝ≥0∞ := fun i ω => ENNReal.ofReal (Real.exp (X i ω / w i)) with hf
  have hfm : ∀ i ∈ s, AEMeasurable (f i) P := fun i hi =>
    ((hX i hi).div_const _).exp.ennreal_ofReal
  have hH := ENNReal.lintegral_mul_prod_norm_pow_le (μ := P) s (g := fun _ => (1 : ℝ≥0∞))
    (f := f) aemeasurable_const hfm (1 - ∑ i ∈ s, w i) (p := w) (by ring)
    (by linarith) (fun i hi => (hw i hi).le)
  have hlhs : ∀ ω, (1 : ℝ≥0∞) ^ (1 - ∑ i ∈ s, w i) * ∏ i ∈ s, f i ω ^ w i =
      ENNReal.ofReal (Real.exp (∑ i ∈ s, X i ω)) := by
    intro ω
    rw [ENNReal.one_rpow, one_mul, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hf]
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      div_mul_cancel₀ _ (hw i hi).ne']
  simp only [hlhs] at hH
  simpa only [lintegral_const, measure_univ, mul_one, ENNReal.one_rpow, one_mul] using hH

end PlanarDrift
