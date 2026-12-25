module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-! Background for the law of the iterated logarithm, §13.2: the tails of a sum of independent
centered bounded variables whose variances add up to one, from above and from below, with explicit
errors for one finite family. The bound `β` of the variables is small, and `λ³ β` is bounded.

The paper computes with three derivatives of `H(λ) = log 𝔼[e^{λY}]` under the tilted law. Here only
the values of `H` are used, so no derivative and no tilted law of a single variable is needed. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PlanarDrift

/-- `H(t) = t²/2 + O(β|t|³)` for `|t| β ≤ 1`, §13.2, with a universal constant.

Proof: for one variable `Z` with the variance `v ≤ β²`, `|e^x - 1 - x - x²/2| ≤ |x|³` for `|x| ≤ 1`
gives `|𝔼[e^{tZ}] - 1 - t²v/2| ≤ |t|³ β v`, then `|log(1+y) - y| ≤ C y²` and `(t²v)² ≤ |t|³ β v`. By
independence (`iIndepFun.mgf_sum`) the logarithms add up, and `∑ v = 1`. The Taylor bounds are in
`Mathlib/Analysis/Complex/Exponential`, and similar steps in `Proofs/Bg/Sums`, Bernstein. -/
def Bg.LogMgf.Stmt : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (Ω ι : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (s : Finset ι) (Z : ι → Ω → ℝ) (β : ℝ),
    (∀ i, Measurable (Z i)) → iIndepFun Z P → (∀ i ∈ s, ∀ᵐ ω ∂P, |Z i ω| ≤ β) →
    (∀ i ∈ s, ∫ ω, Z i ω ∂P = 0) → ∑ i ∈ s, Var[Z i; P] = 1 →
    ∀ t : ℝ, |t| * β ≤ 1 →
      |Real.log (∫ ω, Real.exp (t * ∑ i ∈ s, Z i ω) ∂P) - t ^ 2 / 2| ≤ C * β * |t| ^ 3

/-- The bounds (13.6) and (13.7), §13.2, for `Y = ∑ Z_i` and `C β (1+λ)³ ≤ 1`:
`ℙ[|Y| ≥ λ] ≤ 6 e^{-λ²/2}` and `ℙ[Y ≥ λ - 2] ≥ e^{-λ²/2-2λ} / 6`.

Proof from `Bg.LogMgf`, with `e = 1/10` for the error of `H` on `|t| ≤ λ + 2`. The upper bound is
Markov's inequality for `e^{±λY}`. The lower one follows from
a pointwise inequality for `e^{λY}`, which bounds it by an indicator function and by `e^{(λ±2)Y}`,
and from the values of `H` at `λ` and `λ ± 2`. No tilted law occurs (difference V30). -/
def Bg.TiltedTails.Stmt : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (Ω ι : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (s : Finset ι) (Z : ι → Ω → ℝ) (β : ℝ),
    (∀ i, Measurable (Z i)) → iIndepFun Z P → (∀ i ∈ s, ∀ᵐ ω ∂P, |Z i ω| ≤ β) →
    (∀ i ∈ s, ∫ ω, Z i ω ∂P = 0) → ∑ i ∈ s, Var[Z i; P] = 1 →
    ∀ l : ℝ, 0 ≤ l → C * β * (1 + l) ^ 3 ≤ 1 →
      P {ω | l ≤ |∑ i ∈ s, Z i ω|} ≤ ENNReal.ofReal (6 * Real.exp (-(l ^ 2 / 2))) ∧
      ENNReal.ofReal (Real.exp (-(l ^ 2 / 2 + 2 * l)) / 6) ≤ P {ω | l - 2 ≤ ∑ i ∈ s, Z i ω}

end PlanarDrift
