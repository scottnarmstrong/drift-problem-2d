module

public import PlanarDrift.Defs.Induction

/-! The three facts from which Proposition 4.3 is assembled (`u.s7.lengthone`, (7.32), `u.s7.step`;
§7.8). They are in the original units, and they are what Subsections 7.2–7.7 are for.

The derivatives of the paper are replaced by differences between two lengths `r ≤ r' ≤ 2r`
(difference V2). The shorter length is `s = ⌈g_r^{1/3} r⌉` in `Flow.Step.Stmt`, and `s = 1` in
`Flow.Short.Stmt`; the number `g` of the section is `g_s`, which is comparable with `g_r`. The two
ranges overlap, so that a chain `r, r/2, r/4, …` can be started in the overlap. -/

@[expose] public section

open MeasureTheory Set

namespace PlanarDrift

/-- `u.s7.lengthone`, §7.8: at the length one `|ā_1 - 1| ≤ C η²` and `|η² Q_1 - 4π g₀| ≤ C
η³`, where `4π g₀ = η² Q`. The first bound is Lemma 5.1 (ii). Proof of the second: `W = 𝖯_1(ηb)`
solves `W = (1-Δ)⁻¹(ηb - ηb·∇W)` with `|∇W| ≤ Cη` (`Resolvent.Solves.Stmt`); the kernel of
`(1-Δ)⁻¹` has integral one and does not change the integral of a covariance; the covariances which
contain `ηb·∇W` decay exponentially (`Gauge.Local.Stmt`, which also bounds `∇W`) with a factor
`η³`. -/
def Flow.LengthOne.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀,
      |runningDiffusivity μ η 1 - 1| ≤ C * η ^ 2 ∧
      |η ^ 2 * runningStrength μ η 1 - 4 * Real.pi * coupling η Q 1| ≤ C * η ^ 3

/-- (7.32), §7.8: for `1 ≤ r ≤ 2 g_r^{-1/3}` and `g = g_r`, `|η² Q_r - η² Q_1| ≤
g^{7/5}` and `|ā_r - ā_1| ≤ g^{9/10}`. (The consequence (7.33) for `ĝ_r` is a part of the
assembly of p.flow.)

Proof: `s = 1`, `Flow.LengthOne.Stmt` for `ā_1 ∈ [1/2, 2]`, `Flow.Anchor.Stmt`, and
`Flow.Comparison.Stmt`, `Flow.Coupling.Stmt`, `Flow.Diffusivity.Stmt` at the lengths `K = 1` and
`K = r`, with the same number `Z₀`; for `ā` a sum over dyadic lengths between them. The exponents:
`ε³ = g^{147/100}`, `ε⁴ K ≤ C g^{122/75}`, `ε² = g^{98/100}`, `ε⁵ K² ≤ C g^{178/100}`. -/
def Flow.Short.Stmt : Prop :=
  ∃ P₀ : ℝ, ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 1 ≤ R →
      Induction μ Q η Cst P R → ∀ r : ℝ, 1 ≤ r → r ≤ 2 * coupling η Q r ^ (-(1 / 3) : ℝ) →
        |η ^ 2 * runningStrength μ η r - η ^ 2 * runningStrength μ η 1| ≤
          coupling η Q r ^ (7 / 5 : ℝ) ∧
        |runningDiffusivity μ η r - runningDiffusivity μ η 1| ≤ coupling η Q r ^ (9 / 10 : ℝ)

/-- `u.s7.step`, §7.8, in integrated form: let `r ≥ g_r^{-1/3}`, `r ≤ g_R^{-1/4} R` and
`r ≤ r' ≤ 2r`, and let `ā_t ∈ [1/2, 2]` for `1 ≤ t ≤ r`. Then `|ā_{r'} - ā_r| ≤ g_r^{8/5}`; and if
`g_r/2 ≤ ĝ_r ≤ 2 g_r`, then `1/ĝ` increases by `log (r'/r)` up to an error of at most `g_r^{1/10}`.

Proof: `s = ⌈g_r^{1/3} r⌉ ≤ min r R`, `K = r/s` and `K' = r'/s` are in `[g^{-1/3}/2, 3 g^{-1/3}]`
with `g = g_s`; `Flow.Units.Stmt`, `Flow.Anchor.Stmt`, and `Flow.Comparison.Stmt`,
`Flow.Coupling.Stmt`, `Flow.Diffusivity.Stmt` at `K` and `K'`. Errors: `Λ g^{127/60}` for `η² Q`,
`Λ g^{247/150}` for `ā`. In the difference of `η² Q` replace `Z₀²/σ²` by `(η² Q_r)²/ā_r²`, with an
error `Λ g^{245/100}`, and divide: the errors of `1/ĝ` are `Λ g^{7/60}`, `Λ g^{97/150}` and, from
the second order, `C g`. -/
def Flow.Step.Stmt : Prop :=
  ∃ P₀ : ℝ, ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 1 ≤ R →
      Induction μ Q η Cst P R → ∀ r r' : ℝ, 1 ≤ coupling η Q r ^ (1 / 3 : ℝ) * r → 1 ≤ r →
        r ≤ coupling η Q R ^ (-(1 / 4) : ℝ) * R → r ≤ r' → r' ≤ 2 * r →
        (∀ t ∈ Icc 1 r, runningDiffusivity μ η t ∈ Icc (1 / 2 : ℝ) 2) →
        |runningDiffusivity μ η r' - runningDiffusivity μ η r| ≤ coupling η Q r ^ (8 / 5 : ℝ) ∧
        (runningCoupling μ η r ∈ Icc (coupling η Q r / 2) (2 * coupling η Q r) →
          |(runningCoupling μ η r')⁻¹ - (runningCoupling μ η r)⁻¹ - Real.log (r' / r)| ≤
            coupling η Q r ^ (1 / 10 : ℝ))

end PlanarDrift
