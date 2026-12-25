module

public import PlanarDrift.Defs.Residual

/-! Section 11, all scales together, §11.5: Lemma 11.10 and the steps of its proof.

**The steps** 2 to 5 are deterministic: they are about one realization `b` which satisfies the
bounds `CrudeBounds` (a) and `FewBad` (b), (c), and about any number `a` with `[𝐟]_t ≤ a μ(t)` for
all dyadic `t ≤ 1`. (The paper takes the least such number `A`; the letter `A` is the constant in
`N` here.) They hold under the standing assumptions, because they use the values of the running
diffusivity.

**Constants.** `C₁` is the constant of `Residual.Crude`, which depends on the law. The power `k` of
the logarithm and `A₀` depend on the law, the constant `L` in `Λ` on `P`, `C_*` and the law, and
`η₀` on all of these. Since `L` and `η₀` are chosen in `Standing` for each statement, an assembly
takes the largest `k`, `L` and the smallest `η₀`.

**Test functions with `|x| ≥ N`** contribute at most `g μ(t)`, by `CrudeBounds` and since `A` is
large, §11.5; this is elementary and belongs to the assembly. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- `u.CU.crude`, (a) of Step 1, §11.5: outside an event of probability at most
`g^{4P}`, (11.15) and the bound of the norm of `ρ_r` in `L⁴` hold.

Proof: `Y` is the norm of `e^{-|x|/16} (ρ + |k| + |𝐞|)(x)` in `L^{2000}`, in units of `r`, and
`𝔼[Y^{6000}]` is finite by Minkowski's inequality and Proposition 4.9 of order `6000`. Markov's
inequality, and `P ≥ B`. The two bounds follow from `Y ≤ g^{-P/1000}` by Hölder's inequality; for
the first one, `|𝐟| ≤ r η ρ + …` is not small, so use (11.1) and integrate by parts. -/
def Residual.Crude.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 100 ≤ A → Standing μ Q A fun S _ =>
      S.μ {b | ¬S.CrudeBounds C b} ≤ ENNReal.ofReal (S.g ^ (4 * S.P))

/-- `u.CU.event`, (b) and (c) of Step 1, §11.5: outside an event of probability at most
`g^{7P/2}`, at most `M` squares are bad in each of the families. The paper has `Λ g^{4P}`.

Inputs: `Residual.GoodCount` with `m = 4`, `Residual.CompletionExists`, `Residual.Params`; the
number of pairs `(t, x)` is at most `Λ g^{-P/2}`, since `τ_* ≥ g^{P/4}`. -/
def Residual.FewBad.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S _ => ∀ κ m : ℕ, S.IsDyadic κ m →
      S.μ {b | ¬S.FewBad κ m b} ≤ ENNReal.ofReal (S.g ^ (7 / 2 * S.P))

/-- `u.CU.Dbound`, Step 2, (11.16), §11.5: for a square with centre `r x` and side `τ r`
which has a completion, where `max(g^{P/4}, r⁻¹) ≤ τ ≤ g^{1/40}`, the number `D` of Lemma 11.6
is at most `Λ e^{|x|/8} (a μ(τ)/τ + g)`, and `|∫ 𝐟·φ| ≤ Λ δ (1+a) e^{|x|/8} μ(τ)` for `φ ∈
𝒯_{2τ}(x)`. The number `τ` need not be dyadic: `τ = h` in Step 5.

Inputs: `Residual.TestsDensity`, `Residual.ComparisonSize`, `Residual.Params`. -/
def Residual.DBound.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ C₁ : ℝ, 0 < C₁ → ∃ (k : ℕ) (A₀ : ℝ), ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S L =>
      ∀ (b d : Drift) (a τ : ℝ) (x : Plane), 0 ≤ a → S.CrudeBounds C₁ b → S.AllScales b a →
        max (S.g ^ (S.P / 4)) S.r⁻¹ ≤ τ → τ ≤ S.g ^ (1 / 40 : ℝ) →
        IsCompletion S.μ S.Q S.η S.P S.N S.δ (τ * S.r) (S.r • x) b d →
        IsAverageBound S.η b S.r S.N (τ * S.r) (S.r • x)
            (S.lam k L * Real.exp (‖x‖ / 8) * (a * (S.weight τ / τ) + S.g)) ∧
          ∀ φ : Plane → Plane, IsTestAt (2 * τ) x φ →
            |S.rhs b φ| ≤ S.lam k L * S.δ * (1 + a) * Real.exp (‖x‖ / 8) * S.weight τ

/-- `u.CU.subdivide`, Step 3, §11.5: `K τ_* ≤ t ≤ g^{1/40}` and `|x| ≤ N`.

Inputs: `Residual.DBound`, (b), and `Bg.LatticePartition` at the scale `τ/4`. The constant `A` in `M
= A N²` is large, so that `C M K^{-49/50} ≤ 1/4`. -/
def Residual.Subdivide.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ C₁ : ℝ, 0 < C₁ → ∃ (k : ℕ) (A₀ : ℝ), ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S L =>
      ∀ (κ m : ℕ) (b : Drift) (a : ℝ), S.IsDyadic κ m → 0 ≤ a → S.CrudeBounds C₁ b →
        S.FewBad κ m b → S.AllScales b a → ∀ (j : ℕ) (x : Plane) (φ : Plane → Plane),
          j + κ ≤ m → (1 / 2 : ℝ) ^ j ≤ S.g ^ (1 / 40 : ℝ) → ‖x‖ ≤ S.N →
          IsTestAt ((1 / 2 : ℝ) ^ j) x φ →
            |S.rhs b φ| ≤ (S.lam k L * S.δ * (1 + a) + a / 4) * S.weight ((1 / 2 : ℝ) ^ j) *
              Real.exp (‖x‖ / 8)

/-- `u.CU.smallest`, Step 4, §11.5: `t ≤ K τ_*` and `|x| ≤ N`. The event (b), (c) is not used.

Inputs: if `r ≥ g^{-P/4}`, `CrudeBounds` and (11.13). If `r < g^{-P/4}`, then `b` is a
completion of every square of side `s = τ_* r ∈ [1, 2)`, by Lemma 5.1;
`Residual.ComparisonDensity`, `Residual.DBound` and `Residual.Params`. -/
def Residual.Smallest.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ C₁ : ℝ, 0 < C₁ → ∃ (k : ℕ) (A₀ : ℝ), ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S L =>
      ∀ (κ m : ℕ) (b : Drift) (a : ℝ), S.IsDyadic κ m → 0 ≤ a → S.CrudeBounds C₁ b →
        S.AllScales b a → ∀ (j : ℕ) (x : Plane) (φ : Plane → Plane),
          m ≤ j + κ → ‖x‖ ≤ S.N → IsTestAt ((1 / 2 : ℝ) ^ j) x φ →
            |S.rhs b φ| ≤ S.lam k L * √S.g * (1 + a) * S.weight ((1 / 2 : ℝ) ^ j) *
              Real.exp (‖x‖ / 8)

/-- `u.CU.large`, Step 5, (11.17), §11.5: `g^{1/40} ≤ t ≤ 1` and `|x| ≤ N`; the comparison
with the leading field.

Inputs: `Residual.ComparisonField` and `Residual.ComparisonSize` at the length `r₀ = h r`, averaged
over the completions with `Residual.LocalMean` and `Residual.GoodProb`; `Residual.DBound`, (c),
`Residual.LocalField`. -/
def Residual.Large.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ C₁ : ℝ, 0 < C₁ → ∃ (k : ℕ) (A₀ : ℝ), ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S L =>
      ∀ (κ m : ℕ) (b : Drift) (a : ℝ), S.IsDyadic κ m → 0 ≤ a → S.CrudeBounds C₁ b →
        S.FewBad κ m b → S.AllScales b a → ∀ (j : ℕ) (x : Plane) (φ : Plane → Plane),
          S.g ^ (1 / 40 : ℝ) ≤ (1 / 2 : ℝ) ^ j → ‖x‖ ≤ S.N → IsTestAt ((1 / 2 : ℝ) ^ j) x φ →
            |S.rhs b φ - S.leading ω b φ| ≤
              S.lam k L * (S.g ^ (3 / 5 : ℝ) + S.g ^ (1 / 10 : ℝ) * a) * Real.exp (‖x‖ / 8)

/-- Lemma 11.10, §11.5, proof §11.5: an event of probability at least `1 - g^{3P}/2` on
which `[𝐟]_t ≤ Λ g^{1/2} μ(t)` and `[𝐟]_t ≤ C g^{-εP} t^{1-ε}` for all dyadic `t ≤ 1`, with `ε =
1/1000`, and `[𝐟]_t ≤ [f̂]_t + Λ g^{3/5}` if `t ≥ g^{1/40}`.

Assembly: `Residual.AllScales.proof_of`, from the steps above and `Residual.Gauss` with `T² = C P
log g⁻¹`, which gives the event (d). -/
def Residual.AllScales.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ (k : ℕ) (C A₀ : ℝ), 0 < C ∧ ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S L =>
      S.μ {b | ¬S.Controlled ω C (S.lam k L) b} ≤ ENNReal.ofReal (S.g ^ (3 * S.P) / 2)

end PlanarDrift
