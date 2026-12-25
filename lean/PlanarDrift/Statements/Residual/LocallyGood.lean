module

public import PlanarDrift.Defs.Completion
public import Mathlib.Data.Set.Card

/-! Squares which are not locally good are rare: Lemma 11.4, §11.2, with `u.CU.halonorm`.

**Constants.** `C` is universal. `P₀` depends on the law, through the exponent `B` of Proposition
4.9 for
the order 4 (§11.2: `P` is large), and not on `C_*`. `η₀` depends on `P` and `C_*`.

**Probabilities** are the measures of the exceptional sets, which are measurable by
`Residual.GoodMeasurable`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- `u.CU.halonorm`, §11.2: the normalized Hölder norm in the halo `N□` from the `N²` squares
of side `s` which partition it. The field is continuous, so that the lines between the squares do
not matter. Proof: two points at distance at most `s` are joined by a path through at most three of
the squares; at a larger distance the increment is at most twice the supremum. -/
def Residual.HaloNorm.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (s : ℝ) (x : Plane) (e : Plane → Plane), 1 ≤ N → 0 < s →
    ContinuousOn e (halo N s x) →
    ENNReal.ofReal (N * s) * holderNorm (99 / 100) x (N * s) e ≤ ENNReal.ofReal (C * N ^ 2) *
      ⨆ K : Fin 2 → Fin N, holderNorm (99 / 100) (subCentre x (N * s) N K) s fun y => s • e y

/-- Lemma 11.4 (i), §11.2, proof §11.2: for `1 ≤ s ≤ R`, `N ≤ g_s⁻¹` and `δ ≥ C C_* N² (P
g_s)^{1/2} log g_s⁻¹`, each of the two events that `𝒢(□)` holds and that `□` is locally good has
probability at least `1 - g_s^{9P/10}`.

Inputs: `Residual.HaloNorm`, clauses (R) with `q = 2P log g_s⁻¹` and (E) of `𝒮(R)` in the `N²`
squares, Proposition 4.9 for the order 4, `Residual.LocalMean` (v) and Markov's inequality. No upper
bound
of `δ` is needed. -/
def Residual.GoodProb.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 1 ≤ R →
      Induction μ Q η Cst P R → ∀ s ∈ Icc 1 R, ∀ (N : ℕ) (δ : ℝ), Odd N → 3 ≤ N →
      N ≤ (coupling η Q s)⁻¹ →
      C * Cst * N ^ 2 * √(P * coupling η Q s) * Real.log (coupling η Q s)⁻¹ ≤ δ → ∀ x : Plane,
        μ (goodHalo μ Q η P N δ s x)ᶜ ≤ ENNReal.ofReal (coupling η Q s ^ (9 * P / 10)) ∧
        μ {b | ¬IsLocallyGood μ Q η P N δ s x b} ≤ ENNReal.ofReal (coupling η Q s ^ (9 * P / 10))

/-- Lemma 11.4 (ii), §11.2, proof §11.2. Let `m ∈ ℕ`, and let a finite set of squares of side
`s` be given, with centres in a translate `x₀ + (s/4) ℤ²`; here `S` is the set of their indices. The
probability that more than `C m N²` of them are not locally good is at most `(|S|
g_s^{9P/10})^{m+1}`.

Inputs: (i), `Residual.GoodMeasurable` (the event is determined by the halo), and
`Bg.SeparatedIndep` for `m + 1` halos whose mutual distances are at least `s ≥ 1`. -/
def Residual.GoodCount.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 1 ≤ R →
      Induction μ Q η Cst P R → ∀ s ∈ Icc 1 R, ∀ (N : ℕ) (δ : ℝ), Odd N → 3 ≤ N →
      N ≤ (coupling η Q s)⁻¹ →
      C * Cst * N ^ 2 * √(P * coupling η Q s) * Real.log (coupling η Q s)⁻¹ ≤ δ →
      ∀ (x₀ : Plane) (m : ℕ) (S : Finset (Fin 2 → ℤ)),
        μ {b | C * m * N ^ 2 < ({k | k ∈ S ∧
            ¬IsLocallyGood μ Q η P N δ s (x₀ + (s / 4) • latticePoint k) b}.ncard : ℝ)} ≤
          ENNReal.ofReal ((S.card * coupling η Q s ^ (9 * P / 10)) ^ (m + 1))

end PlanarDrift
