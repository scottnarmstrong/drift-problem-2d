module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic

/-! Background, node `b.holder.exp`: exponential moments. Used at §9.2 (five classes of annuli,
then Jensen's inequality), §9.2 (144 classes of squares), §9.3 (four factors, shells
of one parity) and §10.2. All moments are integrals with values in `[0,∞]`, so that nothing has to
be integrable. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PlanarDrift

/-- `b.holder.exp`, Hölder's inequality for the exponential of a sum, §9.2, §9.3. With one index
it is Jensen's inequality `𝐄 e^{θX} ≤ (𝐄 e^X)^θ`, `0 < θ ≤ 1`, §9.2 and §9.2. Proof: port of
drift-lean `Foundations/ProbIndep/HolderExp.lean`, `integral_exp_sum_le_prod`; from `ENNReal.
lintegral_mul_prod_norm_pow_le`. -/
def Bg.ExpHolder.Stmt : Prop :=
  ∀ (Ω ι : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (s : Finset ι)
    (X : ι → Ω → ℝ) (w : ι → ℝ), (∀ i ∈ s, AEMeasurable (X i) P) → (∀ i ∈ s, 0 < w i) →
    ∑ i ∈ s, w i ≤ 1 →
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ s, X i ω)) ∂P ≤
      ∏ i ∈ s, (∫⁻ ω, ENNReal.ofReal (Real.exp (X i ω / w i)) ∂P) ^ w i

/-- `b.holder.exp`. The exponential moment of a sum of variables which are divided into classes,
such that the variables of one class are independent: Hölder's inequality for the classes and
independence in each of them, §9.2 and §9.2. With one class it is the product of the moments. -/
def Bg.ColoredExp.Stmt : Prop :=
  ∀ (Ω ι κ : Type) [MeasurableSpace Ω] [Fintype κ] [Nonempty κ] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Finset ι) (color : ι → κ) (X : ι → Ω → ℝ),
    (∀ i, AEMeasurable (X i) P) → (∀ c, iIndepFun (fun i : {i // color i = c} => X i) P) →
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ s, X i ω)) ∂P ≤
      ∏ i ∈ s, (∫⁻ ω, ENNReal.ofReal (Real.exp (Fintype.card κ * X i ω)) ∂P) ^
        (1 / Fintype.card κ : ℝ)

/-- `b.holder.exp`, Jensen's inequality for an average in the exponent, §9.2: the
exponential moment of the average of `D(·, y)` over a probability measure `ν` is at most the
average of the exponential moments. A finite average is the case of a measure on a finite set. -/
def Bg.ExpJensen.Stmt : Prop :=
  ∀ (Ω Y : Type) [MeasurableSpace Ω] [MeasurableSpace Y] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure Y) [IsProbabilityMeasure ν] (D : Ω → Y → ℝ), Measurable (Function.uncurry D) →
    (∀ᵐ ω ∂P, Integrable (D ω) ν) →
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∫ y, D ω y ∂ν)) ∂P ≤
      ∫⁻ y, ∫⁻ ω, ENNReal.ofReal (Real.exp (D ω y)) ∂P ∂ν

end PlanarDrift
