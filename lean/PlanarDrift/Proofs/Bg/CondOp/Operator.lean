module

public import PlanarDrift.Statements.Bg.ProbOperator
public import Mathlib.MeasureTheory.Integral.Prod

/-! Proofs of `PlanarDrift.Bg.OperatorContinuity.Stmt`, `PlanarDrift.Bg.OperatorCut.Stmt` and
`PlanarDrift.Bg.IndepCopy.Stmt`, node `b.s7.randomop`, §7.2, §7.5 and §7.5.

* Norm continuity: with finite rank operators `J_k → J`, the maps `b ↦ T b ∘ J_k` are continuous
  for the norm and converge uniformly in `b` to `b ↦ T b ∘ J`.
* The cut-off: the set `{b | ‖E b‖ ≤ A}` is closed.
* The independent copy: the law of `(u, v)` is the product of the laws of `u` and `v`, which is the
  image of `μ ⊗ μ` by `(ω, ω') ↦ (u ω, v ω')`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace PlanarDrift

theorem Bg.OperatorContinuity.proof : Bg.OperatorContinuity.Stmt := by
  intro B X L Y _ _ _ _ _ _ _ T C hC hT J n φ f hJ
  have hu : TendstoUniformly (fun k b => (T b).comp (∑ i, (φ k i).smulRight (f k i)))
      (fun b => (T b).comp J) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hC1 : 0 < |C| + 1 := by positivity
    filter_upwards [(Metric.tendsto_nhds.1 hJ) (ε / (|C| + 1)) (by positivity)] with k hk b
    rw [dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    calc _ ≤ ‖T b‖ * ‖J - ∑ i, (φ k i).smulRight (f k i)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (|C| + 1) * ‖J - ∑ i, (φ k i).smulRight (f k i)‖ := by
          gcongr
          exact (hC b).trans ((le_abs_self C).trans (by linarith))
      _ < (|C| + 1) * (ε / (|C| + 1)) := by
          gcongr
          rwa [← dist_eq_norm, dist_comm]
      _ = ε := by field_simp
  refine hu.continuous (Frequently.of_forall fun k => ?_)
  have e : (fun b => (T b).comp (∑ i, (φ k i).smulRight (f k i)))
      = fun b => ∑ i, (φ k i).smulRight (T b (f k i)) := by
    funext b
    ext x
    simp
  rw [e]
  exact continuous_finsetSum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ X Y) (φ k i)).continuous.comp (hT _)

theorem Bg.OperatorCut.proof : Bg.OperatorCut.Stmt := by
  intro B X Y _ _ _ _ _ _ _ _ E A hE hA
  have hsm : StronglyMeasurable ({b | ‖E b‖ ≤ A}.indicator E) :=
    hE.stronglyMeasurable.indicator (isClosed_le hE.norm continuous_const).measurableSet
  have hb : ∀ b, ‖{b | ‖E b‖ ≤ A}.indicator E b‖ ≤ A := fun b => by
    by_cases h : b ∈ {b | ‖E b‖ ≤ A}
    · rw [Set.indicator_of_mem h]
      exact h
    · rw [Set.indicator_of_notMem h]
      simpa using hA
  refine ⟨hsm, hb, fun μ _ => ⟨?_, ?_⟩⟩
  · exact Integrable.of_bound hsm.aestronglyMeasurable A (ae_of_all _ hb)
  · simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hb)

theorem Bg.IndepCopy.proof : Bg.IndepCopy.Stmt := by
  intro Ω B₁ B₂ Z _ _ _ _ _ μ _ u v G hu hv hi hint hG
  have hp : μ.map (fun ω => (u ω, v ω)) = (μ.prod μ).map (Prod.map u v) :=
    ((indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable).1 hi).trans
      (Measure.map_prod_map μ μ hu hv)
  have huv : AEMeasurable (fun ω => (u ω, v ω)) μ := (hu.prodMk hv).aemeasurable
  have huv' : AEMeasurable (Prod.map u v) (μ.prod μ) := (hu.prodMap hv).aemeasurable
  have h1 : Integrable G (μ.map fun ω => (u ω, v ω)) :=
    (integrable_map_measure hG.aestronglyMeasurable huv).2 hint
  rw [hp] at h1
  have h2 : Integrable (fun q : Ω × Ω => G (u q.1, v q.2)) (μ.prod μ) :=
    (integrable_map_measure hG.aestronglyMeasurable huv').1 h1
  refine ⟨h2, ?_⟩
  calc ∫ ω, G (u ω, v ω) ∂μ = ∫ p, G p ∂(μ.map fun ω => (u ω, v ω)) :=
        (integral_map huv hG.aestronglyMeasurable).symm
    _ = ∫ q, G (u q.1, v q.2) ∂(μ.prod μ) := by
        rw [hp, integral_map huv' hG.aestronglyMeasurable]
        rfl
    _ = ∫ ω, ∫ ω', G (u ω, v ω') ∂μ ∂μ := integral_prod _ h2

end PlanarDrift
