module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Moments.Covariance

/-! For `Flow.Unfold.Stmt` (§7.6): the covariance of two uniformly convergent series of
bounded random variables is the double series of the covariances. -/

public section

open MeasureTheory ProbabilityTheory

namespace PlanarDrift.FlowUnfold

variable {Ω α β : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A series of bounded random variables with summable bounds is bounded and measurable, and its
expectation is the series of the expectations. -/
theorem series_facts [Countable α] {X : α → Ω → ℝ} {x : α → ℝ} {S : Ω → ℝ}
    (mX : ∀ a, AEStronglyMeasurable (X a) μ) (bX : ∀ a ω, |X a ω| ≤ x a) (sx : Summable x)
    (hS : ∀ ω, HasSum (fun a => X a ω) (S ω)) :
    MemLp S 2 μ ∧ HasSum (fun a => ∫ ω, X a ω ∂μ) (∫ ω, S ω ∂μ) := by
  have h2 : HasSum (fun a => ∫ ω, X a ω ∂μ) (∫ ω, S ω ∂μ) :=
    hasSum_integral_of_dominated_convergence (fun a _ => x a) mX
      (fun a => .of_forall fun ω => bX a ω) (.of_forall fun _ => sx) (integrable_const _)
      (.of_forall hS)
  have h3 : AEStronglyMeasurable S μ :=
    aestronglyMeasurable_of_tendsto_ae (u := (Filter.atTop : Filter (Finset α)))
      (f := fun s ω => ∑ a ∈ s, X a ω)
      (fun s => Finset.aestronglyMeasurable_fun_sum s fun a _ => mX a) (.of_forall hS)
  refine ⟨MemLp.of_bound h3 (∑' a, x a) (.of_forall fun ω => ?_), h2⟩
  rw [← (hS ω).tsum_eq]
  exact tsum_of_norm_bounded sx.hasSum fun a => bX a ω

/-- The covariance of two series. -/
theorem hasSum_cov [Countable α] [Countable β] {X : α → Ω → ℝ} {Y : β → Ω → ℝ} {x : α → ℝ}
    {y : β → ℝ} {F G : Ω → ℝ} (k k' : ℝ) (mX : ∀ a, AEStronglyMeasurable (X a) μ)
    (mY : ∀ a, AEStronglyMeasurable (Y a) μ) (bX : ∀ a ω, |X a ω| ≤ x a)
    (bY : ∀ a ω, |Y a ω| ≤ y a) (sx : Summable x) (sy : Summable y)
    (hF : ∀ ω, HasSum (fun a => X a ω) (F ω - k)) (hG : ∀ ω, HasSum (fun a => Y a ω) (G ω - k')) :
    HasSum (fun p : α × β => cov[X p.1, Y p.2; μ]) cov[F, G; μ] := by
  obtain ⟨m1, i1⟩ := series_facts mX bX sx hF
  obtain ⟨m2, i2⟩ := series_facts mY bY sy hG
  have hω : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have x0 (a) : 0 ≤ x a := (abs_nonneg _).trans (bX a hω.some)
  have y0 (a) : 0 ≤ y a := (abs_nonneg _).trans (bY a hω.some)
  have sxy : Summable fun p : α × β => x p.1 * y p.2 := sx.mul_of_nonneg sy x0 y0
  have bXY (p : α × β) (ω : Ω) : |X p.1 ω * Y p.2 ω| ≤ x p.1 * y p.2 := by
    rw [abs_mul]
    exact mul_le_mul (bX _ _) (bY _ _) (abs_nonneg _) (x0 _)
  obtain ⟨-, i3⟩ := series_facts (X := fun (p : α × β) ω => X p.1 ω * Y p.2 ω)
    (S := fun ω => (F ω - k) * (G ω - k')) (fun p => (mX p.1).mul (mY p.2)) bXY sxy fun ω =>
      (hF ω).mul (hG ω) (Summable.of_norm_bounded sxy fun p => bXY p ω)
  have i4 : HasSum (fun p : α × β => (∫ ω, X p.1 ω ∂μ) * ∫ ω, Y p.2 ω ∂μ)
      ((∫ ω, F ω - k ∂μ) * ∫ ω, G ω - k' ∂μ) := by
    have bI {Z : Ω → ℝ} {z : ℝ} (h : ∀ ω, |Z ω| ≤ z) : |∫ ω, Z ω ∂μ| ≤ z := by
      simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := Z) (C := z) (.of_forall h)
    refine i1.mul i2 (Summable.of_norm_bounded sxy fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bI (bX _)) (bI (bY _)) (abs_nonneg _) (x0 _)
  have e : cov[F, G; μ] = cov[fun ω => F ω - k, fun ω => G ω - k'; μ] := by
    have f1 : Integrable F μ := by
      have := (m1.integrable (by norm_num)).add (integrable_const k)
      simpa [Pi.add_def] using this
    have f2 : Integrable G μ := by
      have := (m2.integrable (by norm_num)).add (integrable_const k')
      simpa [Pi.add_def] using this
    rw [covariance_sub_const_left f1, covariance_sub_const_right f2]
  rw [e, covariance_eq_sub m1 m2]
  refine (i3.sub i4).congr_fun fun p => ?_
  rw [covariance_eq_sub]
  · rfl
  · exact MemLp.of_bound (mX _) _ (.of_forall (bX _))
  · exact MemLp.of_bound (mY _) _ (.of_forall (bY _))

end PlanarDrift.FlowUnfold
