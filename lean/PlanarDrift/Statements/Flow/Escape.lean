module

public import PlanarDrift.Defs.Flow
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Subsection 7.1, the displacement (`u.s7.markov`, `u.s7.exit`, `u.s7.paths`, Lemma 7.3,
the first part of (7.28); §7.1 and §7.7).

There is no particle (difference V3). For an exponential time `T` with mean `θ⁻¹ = K²` the
probability `𝐏ˣ[max_{t ≤ T} |X_t - x| ≥ d]` is `exitProb (Metric.ball x d) a b K x`, and for a set
`O` the number `𝐄ˣ[e^{-θτ(O)}] = 𝐏ˣ[τ(O) ≤ T]` is `exitProb O a b K x`. The strong Markov property
is a maximum principle, `Flow.Markov.Stmt`.

Units: see `Defs/Flow.lean`. Only (P2) is used, so it is the hypothesis `FiniteRange μ` here, and
not `IsDriftLaw`; it holds for the law of `b(s ·)` for every real `s ≥ 1` (`Flow.Units.Stmt`), and
Proposition 4.5 needs all of them. The random variables are majorants (rule M); the supremum `λ_j`
is measurable because `exitProb` is continuous in the drift and the point
(`Killed.Continuous.Stmt`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- `u.s7.markov`, (7.5), §7.1, for one field: let `V ⊆ O` be open and `V` bounded,
and let the probability of leaving `O` before the exponential time with mean `K² ≥ 1` be at most
`M` for all starting points in the boundary of `V`. For a starting point in `V` it is at most `λ^θ
M`, where `θ = K⁻²` and `λ` is the probability of leaving `V` before the time with mean one.

If the boundary of `V` meets that of `O`, then `M = 1`, since `exitProb` is one outside `O`. Proof:
`w = exitProb V a b 1` solves `(1+𝓛)w = 0` in `V` and `0 < w < 1`; for `0 < θ ≤ 1` the function
`w^θ` satisfies `(θ+𝓛)w^θ ≥ 0`, since `t ↦ t^θ` is concave, and `1 - w^θ ∈ H¹₀(V)`, since `w` is
bounded below (`Killed.Order.Stmt`). The maximum principle `Good.MaxPrinciple.Stmt` for `M w^θ -
exitProb O`. -/
def Flow.Markov.Stmt : Prop :=
  ∀ (a K M : ℝ) (b : Plane → Plane) (O V : Set Plane), 0 ≤ a → 1 ≤ K → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → IsOpen O → IsOpen V → Bornology.IsBounded V → V ⊆ O → M ∈ Icc (0 : ℝ) 1 →
    (∀ x ∈ frontier V, exitProb O a b K x ≤ M) →
    ∀ y ∈ V, exitProb O a b K y ≤ exitProb V a b 1 y ^ (K ^ 2)⁻¹ * M

/-- `u.s7.exit`, second part, (7.4), §7.1: if unit squares are `δ₀`-good with
probability at least `1-δ₀`, then the numbers `λ_j = cellExit a ℓ j` have expectations at most
`(24e)^{-16}`. They are measurable, less than one, and they depend on the drift in `O_j` only. The
side `ℓ` and `δ₀` are universal.

Proof: `Flow.Exit.Stmt` in the squares of side `ℓ` around the cells of `V_j`, which are in `O_j`,
with `exitProb O_j ≤ exitProb U` (`Killed.Order.Stmt`). First choose `ℓ`, then `δ₀` with `9ℓ²δ₀`
small. For the other clauses: `Killed.Local.Stmt`, `Killed.Continuous.Stmt` and compactness of
`V_j`. -/
def Flow.Percolation.Stmt : Prop :=
  ∃ (δ₀ : ℝ) (ℓ : ℕ), 0 < δ₀ ∧ Odd ℓ ∧ 3 ≤ ℓ ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ]
    (a σ : ℝ), 0 ≤ a → σ ∈ Icc (1 / 2 : ℝ) 2 →
    IsAnchored μ a σ δ₀ δ₀ →
    ∀ j : Fin 2 → ℤ, Measurable (cellExit a ℓ j) ∧ (∀ b, cellExit a ℓ j b < 1) ∧
      (∀ b, cellExit a ℓ j b =
        cellExit a ℓ j (Drift.cut (openSquare ((ℓ : ℝ) • latticePoint j) (3 * ℓ)) b)) ∧
      ∫⁻ b, cellExit a ℓ j b ∂μ ≤ ENNReal.ofReal ((24 * Real.exp 1) ^ (-16 : ℤ))

/-- `u.s7.paths`, §7.1, on any probability space: a family `m_j ∈ [0,1]`, `j ∈ ℤ²`, which
satisfies (7.5) for `|j|_∞ < 2n`, with numbers `λ_j < 1` of expectation at most
`(24e)^{-16}` which are independent in each class modulo `4ℤ²`. Then `m_0` is at most a random
variable `F ≤ 1`, which depends on the `λ_j` only, with expectation at most `e^{-θn}`. (`‖·‖` is
the maximum norm on `ℤ²`.)

Proof, §7.1: choose indices `j_i` which attain the maximum. If `m_0 > 0`, the numbers
`m_{j_i}` increase strictly, so no index occurs twice, and `|j_i|_∞ ≤ 2i`. So `m_0^{1/θ}` is at
most the sum of `∏_{i<n} λ_{j_i}` over the at most `24ⁿ` self-avoiding sequences; each contains
`n/16` indices of one class. Then Jensen's inequality for `t ↦ t^θ`. The independent products:
`iIndepFun` for the class. -/
def Flow.Paths.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lam : (Fin 2 → ℤ) → Ω → ℝ≥0∞) (θ : ℝ) (n : ℕ), θ ∈ Ioc (0 : ℝ) 1 →
    (∀ j, Measurable (lam j)) → (∀ j ω, lam j ω < 1) →
    (∀ j, ∫⁻ ω, lam j ω ∂P ≤ ENNReal.ofReal ((24 * Real.exp 1) ^ (-16 : ℤ))) →
    (∀ c : Fin 2 → ℤ, iIndepFun (fun i : Fin 2 → ℤ => lam (c + 4 • i)) P) →
    ∃ F : Ω → ℝ≥0∞, Measurable F ∧ (∀ ω, F ω ≤ 1) ∧
      ∫⁻ ω, F ω ∂P ≤ ENNReal.ofReal (Real.exp (-(θ * n))) ∧
      ∀ (ω : Ω) (m : (Fin 2 → ℤ) → ℝ≥0∞), (∀ j, m j ≤ 1) →
        (∀ j, ‖j‖ < 2 * n → ∃ j', 0 < ‖j' - j‖ ∧ ‖j' - j‖ ≤ 2 ∧ m j ≤ lam j ω ^ θ * m j') →
        m 0 ≤ F ω

/-- Lemma 7.3, Lemma "Displacement", §7.1: if unit squares are `δ₀`-good with
probability at least `1-δ₀`, then for `θ = K⁻² ≤ 1`, every unit square, here with any centre `x`,
and `d ≥ 1`, the expectation of the supremum over the square of `𝐏ʸ[max_{t ≤ T} |X_t - y| ≥ d]` is
at most `C e^{-cθd}`. `F` is a measurable majorant of the supremum, at most one, so all moments of
the supremum have the same bound.

Proof, §7.1: `Flow.Markov.Stmt` for `O = (-d',d')²`, `V = O_j`, with `m_j` the supremum of
`exitProb O a b K` over the closed square `V_j` if `O_j ⊆ O`, and one otherwise;
`Flow.Percolation.Stmt` and `Flow.Paths.Stmt` with `n` of order `d/ℓ`, and the independence of
distant squares (`Bg.SeparatedIndep.Stmt`). `Killed.Order.Stmt` passes from `O` to the disks. A
square with any centre is covered by four with centres in `ℤ²`. The proof is in
`Proofs/Flow/Square/Escape.lean`. -/
def Flow.Escape.Stmt : Prop :=
  ∃ δ₀ C c : ℝ, 0 < δ₀ ∧ 0 < c ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (a σ : ℝ), 0 ≤ a →
    σ ∈ Icc (1 / 2 : ℝ) 2 → FiniteRange μ →
    IsAnchored μ a σ δ₀ δ₀ →
    ∀ (K d : ℝ) (x : Plane), 1 ≤ K → 1 ≤ d →
      ∃ F : Drift → ℝ≥0∞, Measurable F ∧ (∀ b, F b ≤ 1) ∧
        (∀ b : Drift, ∀ y ∈ openSquare x 1,
          ENNReal.ofReal (exitProb (Metric.ball y d) a b K y) ≤ F b) ∧
        ∫⁻ b, F b ∂μ ≤ ENNReal.ofReal (C * Real.exp (-(c * d / K ^ 2)))

/-- (7.27), §7.7, a part of (7.28): all moments of the supremum over a unit
square of `𝐄ʸ|X_T - y|ⁿ`, where `T` has mean `K²`, are bounded by the powers of `K²`. Proof: the
integral over the distance `d` of `n d^{n-1}` times `Flow.Escape.Stmt`, since the resolvent of the
complement of `B_d(y)` is at most `exitProb (Metric.ball y d) a b K y` (`Killed.Order.Stmt`), and
Minkowski's inequality. The number `δ₀` does not depend on `n` and `m`. -/
def Flow.Moments.Stmt : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ n m : ℕ, ∃ C : ℝ, ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (a σ : ℝ),
    0 ≤ a → σ ∈ Icc (1 / 2 : ℝ) 2 → FiniteRange μ →
    IsAnchored μ a σ δ₀ δ₀ →
    ∀ (K : ℝ) (x : Plane), 1 ≤ K →
      ∃ F : Drift → ℝ≥0∞, Measurable F ∧
        (∀ b : Drift, ∀ y ∈ openSquare x 1,
          ∫⁻ y', ‖y' - y‖ₑ ^ n ∂(resolventLaw a b K y) ≤ F b) ∧
        ∫⁻ b, F b ^ m ∂μ ≤ ENNReal.ofReal (C * K ^ (2 * n * m))

end PlanarDrift
