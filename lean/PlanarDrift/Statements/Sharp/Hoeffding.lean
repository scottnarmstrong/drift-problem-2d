module

public import PlanarDrift.Defs.Residual

/-! Section 13, sums of local variables: Hoeffding's inequality (13.2), §13.1, its
consequence "the sum is `o(g^{1/2})`" along the powers of two, §13.1, and the convergence
of the sum of `g^a`, `a > 1`, over the powers of two, §13.1. Used by the parts `Sharp.Test` (§13.1)
and `Sharp.Iterated` (§13.2).

**Units.** The tiles are the squares `□_z` with centre `r₀ z` and side `r₀`, the halo of `□_z` is
`S.haloAt z = N□_z`. The variables are functions of the drift, "determined by the drift in the halo"
is measurability for `Drift.sigma (S.haloAt z)`. The paper has centered variables; here the
expectation is subtracted. The sums are over a finite set `s`, which may depend on the length.

Nothing here needs the induction statement `𝒮(R)`: `A`, `C_*`, `P` are any real numbers. -/

@[expose] public section

open MeasureTheory Filter Set

namespace PlanarDrift

/-- The data of Section 11 for all lengths `r`, with the same law, `Q`, `A`, `C_*`, `P` and `η`: the
argument of the assertion in `AtAllLengths` is this function. -/
abbrev Scales.family (μ : Measure Drift) [hμ : IsProbabilityMeasure μ] (Q A Cst P η : ℝ) :
    ℝ → Scales :=
  fun r => ⟨μ, hμ, Q, η, A, Cst, P, r⟩

/-- (13.2), §13.1: if `X_z` is determined by the drift in the halo of `□_z` and
`|X_z| ≤ B_z`, then `ℙ[|∑ (X_z - 𝔼[X_z])| > u] ≤ 2 exp(-u² / (2 (N+1)² ∑ B_z²))`. If the sum of the
`B_z²` is zero the right side is `2`.

Proof: the classes of `ℤ²` modulo `N + 1`. Two halos of one class have a distance of at least `r₀ ≥
1`, so `Bg.SeparatedIndep` and (P2) give independence. A class is sub-Gaussian with the parameter
`V_c = ∑_{z ∈ c} B_z²` (Mathlib: `hasSubgaussianMGF_of_mem_Icc`,
`HasSubgaussianMGF.sum_of_iIndepFun`), and `HasSubgaussianMGF.add`, which needs no independence,
gives `(∑_c V_c^{1/2})² ≤ (N+1)² ∑_c V_c` for the whole sum; this is the step with Hölder's
inequality. (`Bg.ColoredHoeffding` itself would give the factor `(N+1)⁴`.) -/
def Sharp.Hoeffding.Stmt : Prop :=
  ∀ S : Scales, IsDriftLaw S.μ S.Q → 1 ≤ S.r₀ →
    ∀ (s : Finset (Fin 2 → ℤ)) (X : (Fin 2 → ℤ) → Drift → ℝ) (B : (Fin 2 → ℤ) → ℝ),
      (∀ z ∈ s, Measurable[Drift.sigma (S.haloAt z)] (X z)) →
      (∀ z ∈ s, ∀ᵐ b ∂S.μ, |X z b| ≤ B z) →
      ∀ u : ℝ, 0 ≤ u →
        S.μ {b | u < |∑ z ∈ s, (X z b - ∫ d, X z d ∂S.μ)|} ≤
          ENNReal.ofReal (2 * Real.exp (-(u ^ 2 / (2 * (S.N + 1) ^ 2 * ∑ z ∈ s, B z ^ 2))))

/-- "In particular, the sum is `o(g^{1/2})` if `N² ∑ b_z² ≤ C g^{1+c}`", §13.1, almost surely along
the powers of two, §13.1. The index `n` stands for the length `r = 2ⁿ`; the set of tiles, the
variables and their bounds may depend on `n` in any way. It is enough that the bounds hold for large
`n`.

Proof: for large `n` one has `r₀ ≥ 1`. By `Sharp.Hoeffding` the probability that the sum is larger
than `ε g^{1/2}` is at most `2 exp(-ε² g^{-c} / (2K))`, which is at most `C g²`, since `g → 0`;
`Sharp.PowerSum`, the lemma of Borel and Cantelli, and a sequence of numbers `ε`. If all `b_z`
vanish, the sum is zero almost surely. -/
def Sharp.LocalSums.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q A Cst P η : ℝ), IsDriftLaw μ Q → 0 < η →
    let S := Scales.family μ Q A Cst P η
    ∀ (s : ℕ → Finset (Fin 2 → ℤ)) (X : ℕ → (Fin 2 → ℤ) → Drift → ℝ) (B : ℕ → (Fin 2 → ℤ) → ℝ)
      (K c : ℝ), 0 < c →
      (∀ᶠ n in atTop, ∀ z ∈ s n,
        Measurable[Drift.sigma ((S (2 ^ n)).haloAt z)] (X n z) ∧ ∀ᵐ b ∂μ, |X n z b| ≤ B n z) →
      (∀ᶠ n in atTop, ((S (2 ^ n)).N + 1 : ℝ) ^ 2 * ∑ z ∈ s n, B n z ^ 2 ≤
        K * (S (2 ^ n)).g ^ (1 + c)) →
      ∀ᵐ b ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        |∑ z ∈ s n, (X n z b - ∫ d, X n z d ∂μ)| ≤ ε * √(S (2 ^ n)).g

/-- The sum of `g_r^a` over the powers of two converges for `a > 1`, §13.1, because `g_r⁻¹ = g₀⁻¹ +
log r`. So events of the probability `C g^a` may be excluded for all large powers of two. -/
def Sharp.PowerSum.Stmt : Prop :=
  ∀ η Q a : ℝ, 0 < η → 0 < Q → 1 < a → Summable fun n : ℕ => coupling η Q (2 ^ n) ^ a

end PlanarDrift
