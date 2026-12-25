module

public import PlanarDrift.Defs.Induction
public import PlanarDrift.Statements.MainTheorems
public import PlanarDrift.Statements.Model.Transfer

/-! Theorems A and C for a law on the space of drifts, §1.2, §1.4, and the steps
of the proof of Theorem A, §4.6. The passage to a random drift on any probability space is that
of `Statements/Model/Transfer.lean`.

**Constants.** `P ≥ max(P₀, 101)` and `C_*` are fixed first; `η₀`, `C₀` and the other constants depend
on them and on the law, and not on `η`, `r`, `R`. -/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PlanarDrift

/-- `HomogenizesAbove` of the main statements for a law on the space of drifts, without the clauses
on unique solutions, which hold for every drift (`Killed.Data`). -/
def HomogenizesAboveOn (μ : Measure Drift) (η₀ C₀ : ℝ) (ahom : ℝ → ℝ) (X : ℝ → Drift → ℝ≥0∞) :
    Prop :=
  (∀ η ∈ Ioc 0 η₀, ahom η ∈ Icc (3 / 4) (4 / 3) ∧ Measurable (X η) ∧ (∀ b, 4 ≤ X η b) ∧
    ∀ R : ℝ, 4 ≤ R → μ {b | ENNReal.ofReal R < X η b} ≤ ENNReal.ofReal (C₀ / Real.log R ^ 100)) ∧
  ∀ U, IsLipschitzDomain U → ∃ C : ℝ, ∀ η ∈ Ioc 0 η₀, ∀ b, ∀ R : ℝ, X η b ≤ ENNReal.ofReal R →
    ∀ f Df h Dh D2h, IsH1 U f Df → IsH2 U h Dh D2h → ∀ uR ubar,
      SolvesDirichlet U 1 (fun x => (η * R) • b (R • x)) f h uR →
      SolvesDirichlet U (ahom η) 0 f h ubar →
      eLpNorm (fun x => uR x - ubar x) 2 (volume.restrict U) ≤
        ENNReal.ofReal (C * √(Real.log (Real.log R) / Real.log R)) *
          (h1Norm U f Df + h2Norm U h Dh D2h)

/-- (4.10), §4.6, Step 1 of the proof of Theorem A, for one square of side `r ≥ 4` with
any centre `x`; the paper takes the largest of a fixed number of them. If `𝒮(R)` holds for every
`R ≥ 1`, then `ℙ[‖r𝐞_r‖ + ℰ_r(□) > C(1+T)(log r)^{-1/2}] ≤ C e^{-cT²} + C (log r)^{-101}`.

Inputs: for `r ≥ 2η^{-2/5}` `Residual.NextScale` and `Excess.NextScale` with `R = r/2`, and `g_r ≤
(log r)⁻¹`; for `r < 2η^{-2/5}` the clauses (R), with `q = P log g_r⁻¹`, and (E) of `InductionAt`, and
`log r ≤ C log g₀⁻¹`. -/
def Drift.OneScale.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ C c η₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < η₀ ∧
      ∀ η ∈ Ioc 0 η₀, (∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R) →
        ∀ r : ℝ, 4 ≤ r → ∀ (x : Plane) (T : ℝ), 0 ≤ T →
          μ {b | ENNReal.ofReal (C * (1 + T) / √(Real.log r)) <
              residualNorm η r x b + gaugeExcess μ η r x r b} ≤
            ENNReal.ofReal (C * Real.exp (-(c * T ^ 2)) + C / Real.log r ^ 101)

/-- Steps 2 and 3 of the proof of Theorem A, §4.6: the random length `X`, with its tail, above
which every square with centre `0` is good. For `S ≥ X` there is a length `r`, a power of two, with
`4 ≤ r ≤ S < 2r`, such that the square of side `S` is `δ`-good at the length `r` for every `δ ≤ 1`
which is at least `C (log log S / log S)^{1/2}`.

Proof: `Drift.OneScale` with `T²` a large multiple of `log log r`, for the finitely many squares of
side `r = 2ⁿ` with centres in `(r/2)ℤ²` which meet the square of side `2r`; the union bound over the
`n` with `2ⁿ > R/2`; the measurability of the two norms (`u.GAUGE.measurable`). For `δ`-good: two
points of the square of side `S` at a distance less than `r/2` lie in one of these squares, and the
squares in `IsGood` are among them. -/
def Drift.GoodAbove.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ C C₀ η₀ : ℝ, 0 < C ∧ 0 < η₀ ∧
      ∀ η ∈ Ioc 0 η₀, (∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R) →
        ∃ X : Drift → ℝ≥0∞, Measurable X ∧ (∀ b, 4 ≤ X b) ∧
          (∀ R : ℝ, 4 ≤ R →
            μ {b | ENNReal.ofReal R < X b} ≤ ENNReal.ofReal (C₀ / Real.log R ^ 100)) ∧
          ∀ b, ∀ S : ℝ, X b ≤ ENNReal.ofReal S → ∃ n : ℕ, 4 ≤ (2 : ℝ) ^ n ∧ (2 : ℝ) ^ n ≤ S ∧
            S < 2 * 2 ^ n ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
              C * √(Real.log (Real.log S) / Real.log S) ≤ δ → IsGoodAt μ η (2 ^ n) δ 0 S b

/-- What the proofs of Theorems A and B and of (1.3) give together, with the same `ahom`, for one
choice of `C_*` and every large `P`. Theorem C continues from here.

Assembly from `Drift.Limit`, `Drift.GoodSquare`, `Drift.GoodAbove`, `Good.DirichletLarge` and the
other inputs of `Drift.TheoremB.proof_of`: the case `δ > δ₀`, that is of bounded `R`, is
`Drift.ShortLength`. -/
def Drift.Common.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ Cst P₀ : ℝ, 1 ≤ Cst ∧ ∀ P : ℝ, P₀ ≤ P → ∃ η₀ C₀ C : ℝ, 0 < η₀ ∧
      ∃ (ahom : ℝ → ℝ) (X : ℝ → Drift → ℝ≥0∞),
        HomogenizesAboveOn μ η₀ C₀ ahom X ∧ HomogenizesOn μ η₀ ahom ∧
        ∀ η ∈ Ioc 0 η₀, (∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R) ∧ RunsTo μ Q η C (ahom η)

/-- `SharpRate` of the main statements for one `η` and one domain, for a law on the space of drifts,
without the clause on unique solutions. -/
def SharpRateOn (μ : Measure Drift) (η : ℝ) (U : Set Plane) (l : ℝ) : Prop :=
  ∀ᵐ b ∂μ, ∀ u : ℝ → Plane → ℝ,
    (∀ R : ℝ, 0 < R →
      SolvesDirichlet U 1 (fun x => (η * R) • b (R • x)) 0 (fun x => x 0) (u R)) →
    limsup (fun R : ℝ => ENNReal.ofReal √(Real.log R / Real.log (Real.log R)) *
      eLpNorm (fun x => u R x - x 0) 2 (volume.restrict U)) atTop =
      ENNReal.ofReal (√(8 * Real.pi) / l)

/-- **All main theorems for a law on the space of drifts**, with one `η₀` and one `ahom`.

Assembly from `Drift.Common`, `Sharp.Rate` and `Bg.FirstEigenvalue`. -/
def Drift.MainTheorems.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ η₀ C₀ C : ℝ, 0 < η₀ ∧ ∃ (ahom : ℝ → ℝ) (X : ℝ → Drift → ℝ≥0∞),
      HomogenizesAboveOn μ η₀ C₀ ahom X ∧ HomogenizesOn μ η₀ ahom ∧
      (∀ η ∈ Ioc 0 η₀, RunsTo μ Q η C (ahom η)) ∧
      ∀ U, IsLipschitzDomain U → U.Nonempty → ∃ l : ℝ, 0 < l ∧ IsFirstEigenvalue U l ∧
        ∀ η ∈ Ioc 0 η₀, SharpRateOn μ η U l

end PlanarDrift
