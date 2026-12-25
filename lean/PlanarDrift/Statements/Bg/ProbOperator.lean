module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-! Background, node `b.s7.randomop`: operators which depend on the drift, §7.2, §7.5 and
§7.5. The space of operators is not separable, so measurability in the operator norm is a
theorem: the corrections `D_z` are operators on `H^{9/10}`, which is
embedded in `L²` by an operator which is a limit of operators of finite rank. Three facts of the
paper have no statement here since Mathlib has them: `(𝐄 D) h = 𝐄[D h]` is
`ContinuousLinearMap.integral_apply`; the expectation of a bilinear expression in two independent
variables is the expression in the expectations (`IndepFun.integral_bilin_comp_comp`), so that it
vanishes if one of them is centered; and expectations in the operator norm are Bochner integrals.
All spaces are in `Type`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace PlanarDrift

/-- `b.s7.randomop`, norm continuity. If `T b` is bounded and depends continuously on `b` for the
strong topology, and `J` is a limit in norm of operators of finite rank, then `T b ∘ J` depends
continuously on `b` in the norm. Here `T b : L² → H^{9/10}` is a resolvent and `J` the embedding,
approximated by averages over small cells. -/
def Bg.OperatorContinuity.Stmt : Prop :=
  ∀ (B X L Y : Type) [TopologicalSpace B] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : B → L →L[ℝ] Y) (C : ℝ), (∀ b, ‖T b‖ ≤ C) → (∀ f, Continuous fun b => T b f) →
    ∀ (J : X →L[ℝ] L) (n : ℕ → ℕ) (φ : ∀ k, Fin (n k) → X →L[ℝ] ℝ) (f : ∀ k, Fin (n k) → L),
      Tendsto (fun k => ∑ i, (φ k i).smulRight (f k i)) atTop (𝓝 J) →
      Continuous fun b => (T b).comp J

/-- `b.s7.randomop`, the cut-off of (7.7), §7.2: the operator `E b` is replaced by
zero where its norm exceeds `A`. The result is strongly measurable in the operator norm, at most
`A`, and integrable for every probability measure. -/
def Bg.OperatorCut.Stmt : Prop :=
  ∀ (B X Y : Type) [TopologicalSpace B] [SecondCountableTopology B] [MeasurableSpace B]
    [OpensMeasurableSpace B] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (E : B → X →L[ℝ] Y) (A : ℝ), Continuous E → 0 ≤ A →
    StronglyMeasurable ({b | ‖E b‖ ≤ A}.indicator E) ∧
    (∀ b, ‖{b | ‖E b‖ ≤ A}.indicator E b‖ ≤ A) ∧
    ∀ (μ : Measure B) [IsProbabilityMeasure μ], Integrable ({b | ‖E b‖ ≤ A}.indicator E) μ ∧
      ‖∫ b, {b | ‖E b‖ ≤ A}.indicator E b ∂μ‖ ≤ A

/-- `b.s7.randomop`, the expectation `𝐄'` of §7.5: if `u` and `v` are independent, then in the
expectation of `G (u, v)` the variable `v` may be taken from a second copy of the sample space. For
the drift, `u` and `v` are its restrictions to two sets at distance at least one, and `G` is a
chain of corrections, some of which see `u` and the others `v`, in any order. -/
def Bg.IndepCopy.Stmt : Prop :=
  ∀ (Ω B₁ B₂ Z : Type) [MeasurableSpace Ω] [MeasurableSpace B₁] [MeasurableSpace B₂]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → B₁) (v : Ω → B₂) (G : B₁ × B₂ → Z), Measurable u → Measurable v → IndepFun u v μ →
    Integrable (fun ω => G (u ω, v ω)) μ → StronglyMeasurable G →
    Integrable (fun q : Ω × Ω => G (u q.1, v q.2)) (μ.prod μ) ∧
    ∫ ω, G (u ω, v ω) ∂μ = ∫ ω, ∫ ω', G (u ω, v ω') ∂μ ∂μ

end PlanarDrift
