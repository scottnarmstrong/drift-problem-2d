module

public import PlanarDrift.Defs.Good
public import PlanarDrift.Defs.Running

/-! The excess `ℰ_r` of the gauge at the length `r` (§3.4), good squares for a realization of the
drift (Definition 3.5), and the induction statement `𝒮(R)` (Definition 3.4, §3.4).

Here `μ` is a law on the space of drifts with `IsDriftLaw μ Q`, the strength of the drift is `η`,
and `g_r = coupling η Q r`, `ā_r = runningDiffusivity μ η r`.

**Measurability** (rule M). The events are sets of drifts, and `μ` of a set which is not known to be
measurable is its outer measure, so the bounds of probabilities are the strong form. That the norm
and the excess are measurable functions of the drift, which gives the second moment its meaning, is
`u.GAUGE.measurable`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- `ℰ_r(□) = ℰ(□; 𝐚_r, ā_r)` for the square `□` with centre `x` and side `S`, §3.4. The paper has
`S = r`. -/
noncomputable def gaugeExcess (μ : Measure Drift) (η r : ℝ) (x : Plane) (S : ℝ) (b : Drift) :
    ℝ≥0∞ :=
  excess x S (density η b r) (stream η b r) (runningDiffusivity μ η r)

/-- `‖r 𝐞_r‖` in the normalized norm of `C^{.99}(□)`, for the square `□` with centre `x` and side
`r`, §3.4. -/
noncomputable def residualNorm (η r : ℝ) (x : Plane) (b : Drift) : ℝ≥0∞ :=
  holderNorm (99 / 100) x r fun y => r • residual η b r y

/-- For the realization `b`, the square with centre `x` and side `S` is `δ`-good at the length `r`
(Definition 3.5, §3.5). See `IsGood` for the hypotheses `r ≥ 1`, `ā_r ∈ [1/2, 2]`, `δ ∈ (0, 1]`,
`S ≥ r`. -/
def IsGoodAt (μ : Measure Drift) (η r δ : ℝ) (x : Plane) (S : ℝ) (b : Drift) : Prop :=
  IsGood (density η b r) (stream η b r) (residual η b r) (runningDiffusivity μ η r) r δ x S

/-- The two clauses of `𝒮(R)` for one length `r`, §3.4: for every square of side `r`, given by
its centre `x`. -/
structure InductionAt (μ : Measure Drift) (Q η Cst P r : ℝ) : Prop where
  /-- (R), the tail: `ℙ[‖r 𝐞_r‖ > C_* (q g_r)^{1/2}] ≤ e^{-q}` for `1 ≤ q ≤ 2P log g_r⁻¹`. -/
  residual_tail : ∀ (x : Plane) (q : ℝ), 1 ≤ q → q ≤ 2 * P * Real.log (coupling η Q r)⁻¹ →
    μ {b | ENNReal.ofReal (Cst * √(q * coupling η Q r)) < residualNorm η r x b} ≤
      ENNReal.ofReal (Real.exp (-q))
  /-- (R), the second moment: `𝔼[‖r 𝐞_r‖²] ≤ C_* g_r`. -/
  residual_moment : ∀ x : Plane,
    ∫⁻ b, residualNorm η r x b ^ 2 ∂μ ≤ ENNReal.ofReal (Cst * coupling η Q r)
  /-- (E): `ℙ[ℰ_r(□) > C_* (P g_r)^{1/2} log g_r⁻¹] ≤ g_r^P`. -/
  excess_tail : ∀ x : Plane,
    μ {b | ENNReal.ofReal (Cst * √(P * coupling η Q r) * Real.log (coupling η Q r)⁻¹) <
        gaugeExcess μ η r x r b} ≤ ENNReal.ofReal (coupling η Q r ^ P)

/-- The induction statement `𝒮(R)`, Definition 3.4, §3.4, for `C_*, P ≥ 1` and `R ≥ 1`:
both clauses hold for every `r ∈ [1, R]` and every square of side `r`. It depends on `η`, on the law
and on the constants `C_*`, `P`. -/
def Induction (μ : Measure Drift) (Q η Cst P R : ℝ) : Prop :=
  ∀ r ∈ Icc 1 R, InductionAt μ Q η Cst P r

end PlanarDrift
