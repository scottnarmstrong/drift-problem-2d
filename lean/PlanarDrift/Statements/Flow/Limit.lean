module

public import PlanarDrift.Defs.FlowThree
public import PlanarDrift.Defs.Induction

/-! Subsection 7.9 and Proposition 4.4, §4.2 and §7.9: the approach of the running
diffusivity to its limit. The combination `three` of the lengths `r`, `r/2`, `r/4` is that of
(7.21). -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift

/-- (7.34), Step 1, §7.9, integrated in `log r`: under `𝒮(R)`, for `r ≥
g_r^{-1/3}`, `r ≤ g_R^{-1/4} R` and `r ≤ r' ≤ 2r`, the combination of three lengths of `ā` changes
between `r` and `r'` by `-(9/8) ā_r g_r² log (r'/r)`, up to `C g_r^{21/10}`. (The paper has `ā` in
place of `ā_r`; the difference is of higher order.)

Proof: as `Flow.Step.Stmt`, with the same number `s = ⌈g_r^{1/3} r⌉` for the lengths `K = r/s`,
`K' = r'/s` and their halves and quarters, `Flow.Comparison.Stmt` and `Flow.DiffusivityThree.Stmt`:
the error is at most `Λ g^{127/60}`. Replace `Z₀` by `η² Q_r` and `σ` by `ā_r`
(`Flow.Coupling.Stmt`, `Flow.DiffusivitySharp.Stmt`); then `Z₀²/(8π²σ³)` becomes `2 ā_r ĝ_r²`. By
`Flow.Running.Stmt`, `|ĝ_r - g_r| ≤ C g_r^{11/10}`. -/
def Flow.StepThree.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R →
        ∀ r r' : ℝ, 1 ≤ coupling η Q r ^ (1 / 3 : ℝ) * r → 1 ≤ r →
          r ≤ coupling η Q R ^ (-(1 / 4) : ℝ) * R → r ≤ r' → r' ≤ 2 * r →
          |three (runningDiffusivity μ η) r' - three (runningDiffusivity μ η) r +
              9 / 8 * runningDiffusivity μ η r * coupling η Q r ^ 2 * Real.log (r' / r)| ≤
            C * coupling η Q r ^ (21 / 10 : ℝ)

/-- Step 3, §7.9: for `g₀^{-1/16} ≤ r ≤ r' ≤ 2 g_{r'}^{-1/3}` the diffusivity changes between
`r` and `r'` by at most `g_{r'}^{11/10}`. Here `g₀ = coupling η Q 1`.

Proof: as `Flow.Short.Stmt`, with `s = 1`, `Flow.Comparison.Stmt` and `Flow.DiffusivitySharp.Stmt`,
and a sum over dyadic lengths: `Λ (g₀^{49/50} r⁻² + g₀^{49/25} log r') ≤ g₀^{11/10} / 2`, since
`49/50 + 1/8 > 11/10`. -/
def Flow.Middle.Stmt : Prop :=
  ∃ P₀ : ℝ, ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 1 ≤ R →
      Induction μ Q η Cst P R → ∀ r r' : ℝ, coupling η Q 1 ^ (-(1 / 16) : ℝ) ≤ r → r ≤ r' →
        r' ≤ 2 * coupling η Q r' ^ (-(1 / 3) : ℝ) →
        |runningDiffusivity μ η r' - runningDiffusivity μ η r| ≤ coupling η Q r' ^ (11 / 10 : ℝ)

/-- Proposition 4.4, Proposition "Approach to the limit", §4.2: if `𝒮(R)` holds for every `R ≥ 1`,
then the limit `ahom` of `ā_r` satisfies `|ā_r - ahom| ≤ C g_r` for `r ≥ 1`, and `|ā_r - ahom -
2 ahom g_r| ≤ C g_r^{11/10}` if `r ≥ g_r^{-1/16}`. The limit exists by `Flow.Running.Stmt`, see
`Drift.Limit.Stmt`; so it is an argument here.

Proof, §7.9. For `r ≥ 4 r₁`, `r₁ ≈ 2 g₀^{-1/3}`: sum `Flow.StepThree.Stmt` over the lengths
`2ⁿ r`; `∑ g_{2ⁿr}² log 2 = g_r + O(g_r²)`, and `three ā_r = (9/16) ā_r + O(g_r^{8/5})` by
`Flow.Step.Stmt`. For `g₀^{-1/16} ≤ r ≤ 4 r₁`: `Flow.Middle.Stmt` and `Flow.Step.Stmt`. For
`1 ≤ r ≤ g₀^{-1/16}`: `BC.SmallLengths.Stmt`. -/
def Flow.Limit.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, (∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R) →
        ∀ ahom : ℝ, Tendsto (runningDiffusivity μ η) atTop (𝓝 ahom) →
          (∀ r : ℝ, 1 ≤ r → |runningDiffusivity μ η r - ahom| ≤ C * coupling η Q r) ∧
          ∀ r : ℝ, 1 ≤ r → coupling η Q r ^ (-(1 / 16) : ℝ) ≤ r →
            |runningDiffusivity μ η r - ahom - 2 * ahom * coupling η Q r| ≤
              C * coupling η Q r ^ (11 / 10 : ℝ)

end PlanarDrift
