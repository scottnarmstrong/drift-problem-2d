module

public import PlanarDrift.Defs.Induction

/-! The results of Section 11 on the residual at the next scale: Proposition 4.10 (§4.5,
proof §11.5) and Proposition 11.11 (§11.5, proof §11.5).

**Constants** (`docs/constants.md`): `C`, `c`, `P₀` and the power `k` depend on the law only; then
`C_*`, `P`; then `η₀`, and the constant in `Λ`, which depend on all of them; then `η`, `R`, `r`, the
square, `T`. "`P` is large" and "`η` is small", which the printed statements leave to the convention
of §4.1, are written out.

**Measurability** (rule M). The probabilities are outer measures of the exceptional sets of drifts,
so the bounds are the strong form. The Hölder norm is measurable by `u.GAUGE.measurable`; nothing
here depends on it. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- **Proposition 4.10**, §4.5; proof §11.5. Assume `𝒮(R)` with `R ≥ η^{-2/5}`. For `R ≤ r ≤
2R`, every square of side `r`, here with the centre `x`, and every `T ≥ 0`, `ℙ[‖r𝐞_r‖ > T g_r^{1/2}]
≤ C e^{-cT²} + g_r^{3P}` with the normalized norm of `C^{.99}`. The constants `C` and `c` depend
neither on `P` nor on `C_*`.

Assembly: `Residual.NextScale.proof_of` in `Proofs/Residual/Assembly.lean`, from
`Residual.AllScales` (Lemma 11.10), `Residual.Gauss` (Lemma 11.9), `Residual.TestsField` (Lemma 11.2
(i)) and (P1). -/
def Residual.NextScale.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C c P₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ P₀ ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, η ^ (-(2 / 5) : ℝ) ≤ R →
        Induction μ Q η Cst P R → ∀ r ∈ Icc R (2 * R), ∀ (x : Plane) (T : ℝ), 0 ≤ T →
          μ {b | ENNReal.ofReal (T * √(coupling η Q r)) < residualNorm η r x b} ≤
            ENNReal.ofReal (C * Real.exp (-(c * T ^ 2)) + coupling η Q r ^ (3 * P))

/-- **Proposition 11.11**, §11.5; proof §11.5. Under the same assumptions there is a number `Λ =
L (log g_r⁻¹)^k`, where `L` depends on `P`, `C_*` and the law, such that, for every square of side
`r`, with probability at least `1 - g_r^{3P}`, for all `y`, `y'` in the square, `r |𝐞_r(y) -
𝐞_r(y')| ≤ Λ g_r^{1/2} (|y-y'|/r)^{49/50} max(|y-y'|/r, g_r^{P/8})^{1/50}`.

Assembly: `Residual.Increments.proof_of`, from the same statements without `Residual.Gauss`. -/
def Residual.Increments.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ (k : ℕ) (P₀ : ℝ), 1 ≤ P₀ ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ L η₀ : ℝ, 0 < L ∧ 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, η ^ (-(2 / 5) : ℝ) ≤ R →
        Induction μ Q η Cst P R → ∀ r ∈ Icc R (2 * R), ∀ x : Plane,
          μ {b | ¬∀ y ∈ openSquare x r, ∀ y' ∈ openSquare x r,
              r * ‖residual η b r y - residual η b r y'‖ ≤
                L * Real.log (coupling η Q r)⁻¹ ^ k * √(coupling η Q r) *
                  ((‖y - y'‖ / r) ^ (49 / 50 : ℝ) *
                    max (‖y - y'‖ / r) (coupling η Q r ^ (P / 8)) ^ (1 / 50 : ℝ))} ≤
            ENNReal.ofReal (coupling η Q r ^ (3 * P))

end PlanarDrift
