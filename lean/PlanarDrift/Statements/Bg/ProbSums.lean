module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-! Background: sums of independent variables which are divided into finitely many classes. Nodes
`b.hoeffding` (used at §5.1, §12.6), `b.bernstein` (used at §11.4) and `b.rosenthal` (used at
§9.2). In all these places the paper divides the summands into classes ("colors") such that the
variables of one class are independent, by (P2), and adds the bounds of the classes. The statements
below contain this step, so `κ` is the set of classes and `Fintype.card κ` their number.

The sum may be infinite, `S` is its value almost surely: at §5.1 the paper removes the tail "by
approximation", at §9.2 the squares `U` cover the plane. A finite sum is a special case
(`hasSum_fintype`), and so are centered variables. The bounds of the squares or variances are
assumed for the finite partial sums, so that no series has a default value. Where a number in a
denominator vanishes, the right side is at least one and the statement is trivial.

Measurability: the summands are almost everywhere measurable, then `S` is too, being a limit almost
everywhere. All facts are for a sample space in `Type`, since they are used on the space of drifts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarDrift

/-- `b.hoeffding`, Hoeffding's inequality with classes, §5.1 and §12.6. Proof: Mathlib has the
case of one class (`hasSubgaussianMGF_of_mem_Icc`,
`HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`), the classes are as in drift-lean,
`Proofs/UpdateConcentration/ColoredHoeffding.lean`, `finite_color_hoeffding`, and Fatou's lemma for
the events gives the infinite sum. -/
def Bg.ColoredHoeffding.Stmt : Prop :=
  ∀ (Ω ι κ : Type) [MeasurableSpace Ω] [Countable ι] [Fintype κ] [Nonempty κ] (P : Measure Ω)
    [IsProbabilityMeasure P] (color : ι → κ) (X : ι → Ω → ℝ) (S : Ω → ℝ) (B : ι → ℝ) (V : ℝ),
    (∀ i, AEMeasurable (X i) P) → (∀ c, iIndepFun (fun i : {i // color i = c} => X i) P) →
    (∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B i) → (∀ s : Finset ι, ∑ i ∈ s, B i ^ 2 ≤ V) →
    (∀ᵐ ω ∂P, HasSum (fun i => X i ω - ∫ ω', X i ω' ∂P) (S ω)) →
    ∀ u : ℝ, 0 ≤ u → P {ω | u < |S ω|} ≤
      ENNReal.ofReal (2 * Fintype.card κ * Real.exp (-(u ^ 2 / (2 * Fintype.card κ ^ 2 * V))))

/-- `b.bernstein`, Bernstein's inequality with classes, §11.4: `M` bounds the variables and `V` the
sum of the variances. Proof: `𝐄 exp(θ(X-𝐄X)) ≤ exp(θ² Var X)` for `2Mθ ≤ 1`, and `θ = min(t/(2V),
1/(2M))` in each class with `t = u / card κ`. -/
def Bg.ColoredBernstein.Stmt : Prop :=
  ∀ (Ω ι κ : Type) [MeasurableSpace Ω] [Countable ι] [Fintype κ] [Nonempty κ] (P : Measure Ω)
    [IsProbabilityMeasure P] (color : ι → κ) (X : ι → Ω → ℝ) (S : Ω → ℝ) (M V : ℝ),
    (∀ i, AEMeasurable (X i) P) → (∀ c, iIndepFun (fun i : {i // color i = c} => X i) P) →
    (∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ M) → (∀ s : Finset ι, ∑ i ∈ s, Var[X i; P] ≤ V) →
    (∀ᵐ ω ∂P, HasSum (fun i => X i ω - ∫ ω', X i ω' ∂P) (S ω)) →
    ∀ u : ℝ, 0 ≤ u → P {ω | u < |S ω|} ≤
      ENNReal.ofReal (2 * Fintype.card κ * Real.exp
        (-min (u ^ 2 / (4 * Fintype.card κ ^ 2 * V)) (u / (4 * Fintype.card κ * M))))

/-- `b.rosenthal`, the inequalities of Marcinkiewicz–Zygmund and Minkowski as they are used at
§9.2: the norm in `L^q`, `2 ≤ q < ∞`, of a sum of independent centered variables is at most `C(q)`
times the square root of the sum of the squares of their norms. The right side is infinite if a
variable is not in `L^q`. Proof: Rosenthal's inequality in CoarseGraining
(`Probability/IndependentSums/Rosenthal/ Corollaries.lean`,
`integral_abs_finsetSum_rpow_rpow_inv_le_rosenthal_polynomial_of_iIndepFun_of_ integral_eq_zero`),
`∑ a_i^q ≤ (∑ a_i²)^{q/2}`, Minkowski for the classes, Fatou. -/
def Bg.ColoredMoments.Stmt : Prop :=
  ∀ q : ℝ≥0∞, 2 ≤ q → q ≠ ∞ → ∃ C : ℝ≥0,
    ∀ (Ω ι κ : Type) [MeasurableSpace Ω] [Countable ι] [Fintype κ] [Nonempty κ] (P : Measure Ω)
      [IsProbabilityMeasure P] (color : ι → κ) (X : ι → Ω → ℝ) (S : Ω → ℝ),
      (∀ i, AEMeasurable (X i) P) → (∀ c, iIndepFun (fun i : {i // color i = c} => X i) P) →
      (∀ᵐ ω ∂P, HasSum (fun i => X i ω - ∫ ω', X i ω' ∂P) (S ω)) →
      eLpNorm S q P ≤ C * Fintype.card κ * (∑' i, eLpNorm (X i) q P ^ 2) ^ (1 / 2 : ℝ)

end PlanarDrift
