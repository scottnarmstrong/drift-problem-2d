module

public import PlanarDrift.Defs.Flow

/-! The units of Section 7 (§7.1, §7.2) and the running quantities in these units
((7.6), (7.13)). With these three statements the rest of the section does not
mention the shorter length `s`: see the introduction of `Defs/Flow.lean`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- The change of units, §7.1, §7.2 and §7.4. The law of `b(s ·)` has finite range for
every real `s ≥ 1`; a square of side `s` is good at the length `s` if and only if the unit square is
a good cell for `b(s ·)` with the strength `s η`; and the exit probabilities agree. For an integer
`s ≥ 1` the law of `b(s ·)` satisfies (P1)–(P4) with `Q/s²` ("since `s` is an integer", §7.2), and
the running quantities at the length `K` are those of `μ` at the length `K s`.

The integral of the covariances may be read over any unit cell in its first variable, since the
laws are stationary under `ℤ²`; for the law of `b(s ·)` one cell is a part of a cell of side `s`,
and the sum over the `s²` parts gives the factor. Proof: `Resolvent.Affine.Stmt`,
`Killed.Affine.Stmt`, `Gauge.Affine.Stmt` with `S = s`, and the invariance of the norms and of the
excess under dilations. -/
def Flow.Units.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ s : ℝ, 1 ≤ s →
    IsProbabilityMeasure (μ.map (Drift.dilate s)) ∧ FiniteRange (μ.map (Drift.dilate s)) ∧
    (∀ (η σ δ : ℝ) (b : Drift) (z : Plane), 0 ≤ η →
      (IsGood (density η b s) (stream η b s) (residual η b s) σ s δ (s • z) s ↔
        IsGoodCell (s * η) (Drift.dilate s b) σ δ z)) ∧
    (∀ (η K : ℝ) (b : Drift) (U : Set Plane) (y : Plane), 0 ≤ η → 0 < K → IsOpen U →
      exitProb ((fun x => s • x) ⁻¹' U) (s * η) (Drift.dilate s b) K y =
        exitProb U η b (K * s) (s • y)) ∧
    ∀ n : ℕ, s = n → IsDriftLaw (μ.map (Drift.dilate s)) (Q / s ^ 2) ∧
      ∀ η K : ℝ, 0 ≤ η → 0 < K →
        runningDiffusivity (μ.map (Drift.dilate s)) (s * η) K = runningDiffusivity μ η (K * s) ∧
        (s * η) ^ 2 * runningStrength (μ.map (Drift.dilate s)) (s * η) K =
          η ^ 2 * runningStrength μ η (K * s)

/-- (7.6), §7.2: under `𝒮(R)`, for a length `s ∈ [1, R]` and `g = g_s`, a square of
side `s` is not `ε`-good at the length `s` with probability at most `g^{P-1}`, where `ε =
g^{49/100}`. The centre is any point. With `Flow.Units.Stmt` this is `IsAnchored` for the law of
`b(s ·)`. For Proposition 4.5 note that `ε ≤ δ₀` if `η` is small, and that good squares remain good
for a larger `δ`. We take `g = g_s`, where the paper has `g = g_{r₀}`; the two are comparable
(§7.2).

Proof, §7.2: clause (R) of `𝒮(R)` with `q = P log g⁻¹` and clause (E); the bounds are less
than `c ε`, since `49/100 < 1/2`; and `s ‖𝐞_s‖_{C^{1/8}} ≤ C ‖s 𝐞_s‖_{C^{.99}}` in the normalized
norms. -/
def Flow.Anchor.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ Cst P : ℝ, 1 ≤ Cst →
    1 ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, Induction μ Q η Cst P R →
      ∀ s ∈ Icc 1 R, ∀ x : Plane,
        μ {b | ¬IsGoodAt μ η s (coupling η Q s ^ (49 / 100 : ℝ)) x s b} ≤
          ENNReal.ofReal (coupling η Q s ^ (P - 1))

/-- (7.13), §7.4, in units of `s`. With `θ = K⁻²` the field `W_i = θ(x_i - 𝖯_θ
x_i)` is `a 𝖯_θ b_i` (`Resolvent.Poly.Stmt`), and `∑_z cov[∫_{□_0} W₁, ∫_{□_z} W₁] = a² Q_K`,
`(θ/4) 𝔼 ∫_{□_0} (𝖯_θ |· - x|²)(x) dx = ā_K`, where `□_z` is the unit square with centre `z`. In
the second identity the square is expanded. The sums and integrals converge absolutely; the first
one by `Covariance.Stmt`. Integration over `□_0` in place of `[0,1)²`, §7.7, and over the cells:
stationarity. -/
def Flow.Observables.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ a K : ℝ, 0 ≤ a →
    0 < K →
    (∀ (b : Drift) (y : Plane) (i : Fin 2), a * resolventMean a b K b y i =
      (K ^ 2)⁻¹ * (y i - resolventMean a b K (fun x => x i) y)) ∧
    HasSum (fun z : Fin 2 → ℤ =>
        cov[fun b : Drift => ∫ y in openSquare 0 1, a * resolventMean a b K b y 0,
          fun b : Drift => ∫ y in openSquare (latticePoint z) 1, a * resolventMean a b K b y 0; μ])
      (a ^ 2 * runningStrength μ a K) ∧
    Integrable (fun b : Drift => ∫ x in openSquare 0 1,
      (resolventMean a b K (fun y => ‖y‖ ^ 2) x -
        2 * ∑ i, x i * resolventMean a b K (fun y => y i) x + ‖x‖ ^ 2)) μ ∧
    (4 * K ^ 2)⁻¹ * ∫ b : Drift, (∫ x in openSquare 0 1,
      (resolventMean a b K (fun y => ‖y‖ ^ 2) x -
        2 * ∑ i, x i * resolventMean a b K (fun y => y i) x + ‖x‖ ^ 2)) ∂μ =
      runningDiffusivity μ a K

end PlanarDrift
