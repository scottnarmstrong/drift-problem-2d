module

public import PlanarDrift.Defs.Residual

/-! The parameters of Section 11, §11.4 (`u.CU.params`): two files of inequalities for the
bookkeeping of powers of `g`, used in all later steps. -/

@[expose] public section

open MeasureTheory Set

namespace PlanarDrift

/-- "`Λ g^c ≤ 1` for each of the finitely many exponents `c > 0`", §11.4: any power of `log g⁻¹`
times any constant is smaller than any negative power of `g`, and `log g⁻¹` is large. The number
`η₀` does not depend on the length `r`. For `r ≥ 1` and all smaller `r`, `g_r ≤ g₀ = η²Q/(4π)`. -/
def Residual.SmallPower.Stmt : Prop :=
  ∀ (Q a L : ℝ) (k : ℕ), 0 < Q → 0 < a → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ r : ℝ,
    0 < coupling η Q r ∧ L ≤ Real.log (coupling η Q r)⁻¹ ∧
      L * Real.log (coupling η Q r)⁻¹ ^ k * coupling η Q r ^ a ≤ 1

/-- The inequalities of §11.4 for the data `S`, with a constant `C` of the law, where `ε` is
any number fixed in advance: "`g` is small" is `g ≤ ε`, and "`δ` is small" is `δ ≤ ε`. -/
structure Residual.IsRegular (S : Scales) (C ε : ℝ) : Prop where
  g_pos : 0 < S.g
  g_le : S.g ≤ ε
  le_log : ε⁻¹ ≤ Real.log S.g⁻¹
  /-- `g⁻¹ = g₀⁻¹ + log r ≤ C r⁵`, since `r ≥ η^{-2/5}`, §11.4. -/
  inv_le : S.g⁻¹ ≤ C * S.r ^ 5
  /-- `g^{1/10} r` is large, and `h` is comparable with `g^{1/10}`, §11.4. -/
  le_r₀ : ε⁻¹ ≤ S.r₀
  le_h : S.g ^ (1 / 10 : ℝ) / 2 ≤ S.h
  h_le : S.h ≤ S.g ^ (1 / 10 : ℝ)
  /-- `N` is an odd integer between `A P log g⁻¹` and `A P log g⁻¹ + 2`, §11.4. -/
  odd_N : Odd S.N
  le_N : S.A * S.P * Real.log S.g⁻¹ ≤ S.N
  N_le : S.N ≤ S.A * S.P * Real.log S.g⁻¹ + 2
  δ_pos : 0 < S.δ
  δ_le : S.δ ≤ ε
  /-- `σ = ā_{r₀} ∈ [1/2, 2]`, and `|σ - 1| ≤ C g₀^{3/5}`, §11.4, §11.5. -/
  σ_mem : S.σ ∈ Icc (1 / 2 : ℝ) 2
  σ_le : |S.σ - 1| ≤ C * coupling S.η S.Q 1 ^ (3 / 5 : ℝ)
  /-- The lengths `s` of §11.4, at which Lemma 11.4 and Lemma 11.6 are applied. The first
  clause gives `s ≤ R`; the last ones are hypotheses of these lemmas. The length `r₀` is one of
  them. -/
  lengths : ∀ s : ℝ, max 1 (S.g ^ (S.P / 4) * S.r) ≤ s → s ≤ S.g ^ (1 / 40 : ℝ) * S.r →
    2 * s ≤ S.r ∧ S.g ≤ coupling S.η S.Q s ∧ coupling S.η S.Q s ≤ 2 * S.g ∧
    coupling S.η S.Q s ^ S.P ≤ 2 * S.g ^ S.P ∧ runningDiffusivity S.μ S.η s ∈ Icc (1 / 2 : ℝ) 2 ∧
    |runningDiffusivity S.μ S.η s - S.σ| ≤ C * S.g ^ (3 / 5 : ℝ) ∧
    |runningDiffusivity S.μ S.η s - S.σ| ≤ S.δ ∧ S.N ≤ (coupling S.η S.Q s)⁻¹ ∧
    100 * S.P * Real.log (coupling S.η S.Q s)⁻¹ ≤ S.N

/-- `u.CU.params`, §11.4: the inequalities hold under the standing assumptions, for every `A ≥
100` and every `ε > 0`.

Inputs: Proposition 4.3 for the running diffusivity at the lengths `1 ≤ s ≤ r`,
`Residual.SmallPower`, and
the formula for `g_r`. For `s ≥ g^{P/4} r` one has `g_s⁻¹ ≥ g⁻¹ - (P/4) log g⁻¹`. -/
def Residual.Params.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C : ℝ, 0 < C ∧ ∀ A ε : ℝ, 100 ≤ A → 0 < ε →
      Standing μ Q A fun S _ => Residual.IsRegular S C ε

end PlanarDrift
