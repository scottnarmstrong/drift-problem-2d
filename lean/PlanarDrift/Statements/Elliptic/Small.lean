module

public import PlanarDrift.Defs.Induction
public import PlanarDrift.Defs.Small

/-! Section 5, small scales: Lemma 5.1 and Proposition 4.2, §§5–5.2. Lemma 3.2 is `Covariance.Stmt`
of part Model.

The statements are in the original units, so the kernel is `G_r = smoothing r`; a derivative of
`r𝐞_r` has one more factor `r`. In the paper, in units of `r`, the residual is `r𝐞_r(r·)` and the
drift `β = ηr 𝐛(r·)`. The constants are universal, except in the last three statements, where they
depend on the law, and only through `Q` in `g₀ = η²Q/(4π)`. Probabilities of sets are outer
measures; the sets are measurable by `Gauge.NormsMeasurable`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-! ### Small amplitude: Lemma 5.1 -/

/-- Lemma 5.1 (i), §5.1, proof §5.1: for `ηr ≤ c` and every realization, `ρ_r - 1`,
`k_r` and the residual are at most `C ηr`. The bound of the derivative of the residual is in the
proof, §5.1. The Hölder norm is that of `r𝐞_r` in `C^{.99}` of any square of side `r`.

Proof: by `Gauge.Divergence`, `w = ρ_r` satisfies `w = 1 + r²∇·(G_r * (ηbw))`, and it is bounded
(`Gauge.Density`); the operator has norm at most `C ηr` by `Bg.YukawaBasic`. So the identification
of the solution of the paper is not needed. -/
def BC.Series.Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (η r : ℝ) (b : Plane → Plane), 0 < η → 0 < r → η * r ≤ c →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    (∀ x, |density η b r x - 1| ≤ C * (η * r) ∧ |stream η b r x| ≤ C * (η * r) ∧
      ‖r • residual η b r x‖ ≤ C * (η * r) ∧
      ‖r ^ 2 • fderiv ℝ (residual η b r) x‖ ≤ C * (η * r)) ∧
    ∀ z : Plane, holderNorm (99 / 100) z r (fun x => r • residual η b r x) ≤
      ENNReal.ofReal (C * (η * r))

/-- Lemma 5.1 (ii), §5.1, proof §5.1: `|ā_r - 1| ≤ C (ηr)²`. The term of first order
vanishes, because the mean of the drift over a cell is zero.

Proof: the identity for `𝔼|X_T - x|²` is `Resolvent.Poly` for `φ(y) = |y-x|²`; `f(y) = b(y)·(y-x)`
has linear growth, `v = G_r * f`, and `Resolvent.Solves` for `v`; `Drift.Mean` for the average over
the cell. -/
def BC.Diffusivity.Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η r : ℝ),
    IsDriftLaw μ Q → 0 < η → 0 < r → η * r ≤ c → |runningDiffusivity μ η r - 1| ≤ C * (η * r) ^ 2

/-- Lemma 5.1 (iii), §5.1, proof §5.1: the excess is at most twice the distance `B` of
the field from `σ I`, where `|𝐚 - σ I|² = (ρ-σ)² + k²`. It is a statement about any field with
`ρ ≥ 3/4`; for the gauge this follows from `BC.Series` if `ηr ≤ c`. Proof: the constant competitors,
`Coarse.coarseForm_le`. -/
def BC.ExcessBound.Stmt : Prop :=
  ∀ (z : Plane) (l σ B : ℝ) (ρ k : Plane → ℝ), 0 < l → IsCoeff (openSquare z l) ρ k → 3 / 4 ≤ σ →
    0 ≤ B → (∀ᵐ x ∂volume.restrict (openSquare z l),
      3 / 4 ≤ ρ x ∧ (ρ x - σ) ^ 2 + k x ^ 2 ≤ B ^ 2) →
    excess z l ρ k σ ≤ ENNReal.ofReal (2 * B)

/-! ### Linear functionals of the drift -/

/-- (5.4), Step 1, §5.1: Hoeffding's inequality for `∫ K · (𝐛 - 𝔼𝐛)`, `K ∈ L¹`, with the
integrals of `|K|` over the unit cells. The factor `ηr` and the squares `I_z` of the paper belong to
its units.

Proof: `Bg.ColoredHoeffding` with the four classes modulo `2ℤ²`; the integrals over the cells of one
class are independent by (P2), `Drift.Independent` and `Bg.SeparatedIndep`, where a cell may be
replaced by its interior; `∫ K · 𝔼𝐛 = 𝔼 ∫ K · 𝐛` by Fubini. The infinite sum converges absolutely,
so no approximation of `K` is needed. -/
def BC.Concentration.Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ),
    IsDriftLaw μ Q → ∀ K : Plane → Plane, Integrable K → ∀ t : ℝ, 0 ≤ t →
    μ {b | t * √(∑' n : Fin 2 → ℤ, (∫ x in {x | x - latticePoint n ∈ unitCell}, ‖K x‖) ^ 2) <
        |∫ x, ⟪K x, b x - meanDrift μ x⟫|} ≤ ENNReal.ofReal (C * Real.exp (-(c * t ^ 2)))

/-- (5.5), §5.1: the same with the norm of `K` in `L²`. From `BC.Concentration`, by
the Cauchy–Schwarz inequality in the cells. -/
def BC.ConcentrationL2.Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ),
    IsDriftLaw μ Q → ∀ K : Plane → Plane, Integrable K → MemLp K 2 volume → ∀ t : ℝ, 0 ≤ t →
    μ {b | t * √(∫ x, ‖K x‖ ^ 2) < |∫ x, ⟪K x, b x - meanDrift μ x⟫|} ≤
      ENNReal.ofReal (C * Real.exp (-(c * t ^ 2)))

/-! ### The residual and its linear part -/

/-- (5.3), §5.1, before the choice `r ≤ η^{-2/5}`, for which `(ηr)² ≤ η`: the
difference of the residual and its linear part, and the derivative of the difference.

Proof: `𝐞_r - 𝐞_r^lin = G_r * (ηb(ρ_r-1)) + η G_r * 𝔼𝐛`; `BC.Series` for the first term; for the
second `Bg.PeriodicPoisson`, `𝔼𝐛 = ΔM`, and `G_r * ΔM = r⁻²(G_r * M - M)`, with `r ≥ 1`. -/
def BC.Remainder.Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η r : ℝ),
    IsDriftLaw μ Q → 0 < η → 1 ≤ r → η * r ≤ c → ∀ b : Drift,
    ContDiff ℝ 1 (linearResidual μ η r b) ∧ ∀ x : Plane,
      ‖r • (residual η b r x - linearResidual μ η r b x)‖ ≤ C * (η + (η * r) ^ 2) ∧
      ‖r ^ 2 • (fderiv ℝ (residual η b r) x - fderiv ℝ (linearResidual μ η r b) x)‖ ≤
        C * (η + (η * r) ^ 2)

/-- `u.BC.residual`, Step 2, for the linear part, §5.1: its norm in `C^{.99}` of a square of
side `r` is of order `η`, with a Gaussian tail; for every `r > 0`. Proof: `BC.ConcentrationL2` with
`K = r G_r(x-·)` and with differences, whose norms in `L²` are those of `Bg.YukawaModulus`; then
`Bg.Chaining` with `β =.99`, for each component. -/
def BC.LinearResidual.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η r : ℝ),
    IsDriftLaw μ Q → 0 < η → 0 < r → ∀ (z : Plane) (q : ℝ), 1 ≤ q →
    μ {b | ENNReal.ofReal (C * η * √q) <
        holderNorm (99 / 100) z r fun x => r • linearResidual μ η r b x} ≤
      ENNReal.ofReal (Real.exp (-q))

/-- `u.BC.excess`, Step 3, for the linear part, §5.1: the supremum over a square of side
`r ≥ 1` of the divergence and of the curl. The factor `1 + log r` is that of the bound at one point,
and `r⁴` the number of points of a net.

Proof: `BC.Concentration` with `K = r² ∇G_r(x-·)`; the sum over the cells is at most `C(1 + log r)`
by `Bg.YukawaDeriv`; between the points of the net the change is at most `Cη` by `Bg.YukawaModulus`.
-/
def BC.LinearSup.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η r : ℝ),
    IsDriftLaw μ Q → 0 < η → 1 ≤ r → ∀ (z : Plane) (t : ℝ), 1 ≤ t →
    μ {b | ∃ x ∈ openSquare z r, C * t * η * √(1 + Real.log r) <
        r ^ 2 * (|divergence (linearResidual μ η r b) x| + |curl (linearResidual μ η r b) x|)} ≤
      ENNReal.ofReal (C * r ^ 4 * Real.exp (-t ^ 2))

/-! ### The start of the induction -/

/-- `u.BC.residual`, clause (R) of `𝒮(η^{-2/5})`, §5.1, for every `q ≥ 1`. From
`BC.LinearResidual`, `BC.Remainder` and `g₀ ≤ 2 g_r`, hence `η ≤ C(Q) g_r^{1/2}`, for
`r ≤ η^{-2/5}`. -/
def BC.ResidualTail.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C η₀ : ℝ, 1 ≤ C ∧ 0 < η₀ ∧ ∀ η r : ℝ, 0 < η → η ≤ η₀ → 1 ≤ r → r ≤ η ^ (-(2 / 5) : ℝ) →
    ∀ z : Plane,
      (∀ q : ℝ, 1 ≤ q → μ {b | ENNReal.ofReal (C * √(q * coupling η Q r)) < residualNorm η r z b} ≤
        ENNReal.ofReal (Real.exp (-q))) ∧
      ∫⁻ b, residualNorm η r z b ^ 2 ∂μ ≤ ENNReal.ofReal (C * coupling η Q r)

/-- `u.BC.excess`, clause (E) of `𝒮(η^{-2/5})`, §§5.1–5.2, with `C` and `η₀` independent of
`P ≥ 1`. From `BC.ExcessBound` with `σ = ā_r`, `BC.Diffusivity`, `BC.Remainder` and `BC.LinearSup`
with `t²` a large multiple of `P log g_r⁻¹`; `1 + log r ≤ log g_r⁻¹` and `r ≤ g_r⁻¹`. -/
def BC.ExcessTail.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C η₀ : ℝ, 1 ≤ C ∧ 0 < η₀ ∧ ∀ η r P : ℝ, 0 < η → η ≤ η₀ → 1 ≤ r → r ≤ η ^ (-(2 / 5) : ℝ) →
    1 ≤ P → ∀ z : Plane,
      μ {b | ENNReal.ofReal (C * √(P * coupling η Q r) * Real.log (coupling η Q r)⁻¹) <
        gaugeExcess μ η r z r b} ≤ ENNReal.ofReal (coupling η Q r ^ P)

/-- **Proposition 4.2**, Small scales, §4.1: `𝒮(η^{-2/5})` holds with constants `C_* ≥ C`; `C` and
`η₀`
depend on the law, but neither on `P` nor on `C_*`. -/
def BC.Small.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C η₀ : ℝ, 1 ≤ C ∧ 0 < η₀ ∧ ∀ η P Cst : ℝ, 0 < η → η ≤ η₀ → 1 ≤ P → C ≤ Cst →
      Induction μ Q η Cst P (η ^ (-(2 / 5) : ℝ))

end PlanarDrift
