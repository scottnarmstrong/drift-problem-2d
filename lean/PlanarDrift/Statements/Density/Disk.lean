module

public import PlanarDrift.Defs.Density

/-! Subsections 10.1 and 10.2 (§§10.1–10.2): the moments of `Θ_d(x)`, the maximum bound Lemma 10.1,
the lower bound Lemma 10.2, and the moments of the density and of its inverse at a point,
l.DM.density.

A field is a measurable function `b` with `|b| ≤ 1`. `𝖦f` is the integral of `f` against
`killedGreen U η b 0`, and `𝖦*f` is `killedAdjoint U η b 0 f`. The constants of the statements for
one field are universal; `C`, `B` and `P₀` in the others depend on the order `p` and on the law. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### Positive solutions in a disk -/

/-- `u.s910.Theta.moments`, (10.3), §10.1: under `𝒮(R)`, `𝔼[Θ_d(x)^p] ≤ g_d^{-B}`
for `0 < d ≤ max(η⁻¹, g_R⁵ R)`. The paper has `p ≥ 4`; smaller orders follow by Jensen's inequality.
From `Density.Oscillation.Stmt` (Proposition 4.8), Jensen's inequality for the average over the
disk, and
the joint measurability in `Density.HarnackRatio.Stmt`. -/
def Density.ThetaMoments.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ p : ℝ, 1 ≤ p → ∃ B P₀ : ℝ, 0 < B ∧ UnderInduction μ Q P₀ fun _ _ η R =>
      ∀ d : ℝ, 0 < d → d ≤ max η⁻¹ (coupling η Q R ^ 5 * R) → ∀ x : Plane,
        ∫⁻ b : Drift, ENNReal.ofReal (theta η b d x ^ p) ∂μ ≤
          ENNReal.ofReal (coupling η Q d ^ (-B))

/-- `u.s910.truncation`, (10.4), §10.1: in a disk `B` of radius `d`, a bounded
solution `v ∈ H¹₀(B)` of `-∇·(w∇v) + F·∇v = f` with `f ≥ 0`, a positive weight `w` and a
divergence-free field `F` is at most `C d² ‖w⁻¹‖ ‖f‖` with the normalized norms of `L⁴(B)`. Both
signs of the drift are covered by `F` and `-F`. The function `v` is bounded, so `(v - t)₊²` is an
admissible test for `∇·F = 0`; the solutions in the lemma are bounded by `Killed.Kernel.Stmt`.

Proof: §10.1, with `Bg.SobolevW11.Stmt` in place of the embedding `W₀^{1,8/5} ⊂ L⁸`, and an
iteration over the levels in place of the differential inequality for `Ψ` (difference V29). -/
def Density.Truncation.Stmt : Prop :=
  ∃ C : ℝ, ∀ (x : Plane) (d : ℝ) (w f v : Plane → ℝ) (p F : Plane → Plane), 0 < d →
    ContinuousOn w (closedBall x d) → (∀ y ∈ closedBall x d, 0 < w y) →
    MemLp F 2 (volume.restrict (ball x d)) →
    (∀ φ, IsTest (ball x d) φ → ∫ y in ball x d, ⟪F y, ∇ φ y⟫ = 0) →
    (∀ y, 0 ≤ f y) → MemLp f 4 (volume.restrict (ball x d)) → IsH10 (ball x d) v p →
    (∃ M : ℝ, ∀ᵐ y ∂volume.restrict (ball x d), |v y| ≤ M) →
    (∀ φ, IsTest (ball x d) φ →
      ∫ y in ball x d, (w y * ⟪p y, ∇ φ y⟫ + ⟪F y, p y⟫ * φ y) = ∫ y in ball x d, f y * φ y) →
    ∀ᵐ y ∂volume.restrict (ball x d), v y ≤ C * d ^ 2 *
      (⨍ y' in ball x d, (w y')⁻¹ ^ 4) ^ (1 / 4 : ℝ) * (⨍ y' in ball x d, f y' ^ 4) ^ (1 / 4 : ℝ)

/-- Lemma 10.1, Lemma "Maximum bound", §10.1, proof §10.1: (i) `𝖦1 ≤ C d² Θ_d(x)²` in
`B_d(x)`; (ii) for `f ≥ 0` in `L⁴` and every positive solution `w` in `B_{3d}(x)`,
`𝖦*f ≤ C d² Θ_d(x) ‖f‖ w/w(x)`, with the normalized norm of `L⁴`. The paper normalizes `w(x) = 1`.

Proof: `Density.Truncation.Stmt` with `F = ± (∇w + η w b)`, for `v = 𝖦1` and `v = w⁻¹ 𝖦*f`;
`Killed.Solves.Stmt`, `Killed.Adjoint.Stmt`, `Density.Theta.Stmt` (i). -/
def Density.Moser.Stmt : Prop :=
  ∃ C : ℝ, ∀ (η d : ℝ) (b : Plane → Plane) (x : Plane), 0 ≤ η → 0 < d → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) →
    (∀ y ∈ ball x d, (killedGreen (ball x d) η b 0 y).real univ ≤ C * d ^ 2 * theta η b d x ^ 2) ∧
    ∀ f : Plane → ℝ, (∀ y, 0 ≤ f y) → MemLp f 4 (volume.restrict (ball x d)) →
      ∀ w ∈ posSols η b (ball x (3 * d)), ∀ y ∈ ball x d,
        killedAdjoint (ball x d) η b 0 f y ≤
          C * d ^ 2 * theta η b d x * (⨍ y' in ball x d, f y' ^ 4) ^ (1 / 4 : ℝ) * (w y / w x)

/-! ### The upper bound for the density -/

/-- `u.s910.upper`, (10.7), §10.2, for each realization: if `3d ≤ r`, then
`ρ_r(x) ≤ C (r/d)² Θ_d(x) Θ_{3d}(x)² (1 + ⨍_{B_r(x)} ρ_r)`. The paper has `r/d ≤ 6 g_r⁻⁵` here.

Proof: §10.2, with the solution `w` in `B_{3d}(x)` which is equal to `ρ_r` on the boundary
(`Killed.Data.Stmt`), positive by `Density.SmallHarnack.Stmt` (iii). `Good.Comparison.Stmt`,
`Density.Moser.Stmt` in `B_{3d}(x)`, `Density.Theta.Stmt`, duality for `𝖦` and `𝖦*`. The disk
`B_{9d}(x)` in `Θ_{3d}(x)` need not lie in `B_r(x)`. -/
def Density.UpperPoint.Stmt : Prop :=
  ∃ C : ℝ, ∀ (η r d : ℝ) (b : Plane → Plane) (x : Plane), 0 < η → 0 < d → 3 * d ≤ r →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) →
      density η b r x ≤ C * (r / d) ^ 2 * theta η b d x * theta η b (3 * d) x ^ 2 *
        (1 + ⨍ y in ball x r, density η b r y)

/-- `u.s910.massball`, §10.2: under `𝒮(R)`, every moment of the average of `ρ_r` over `B_r(x)`
is bounded, `1 ≤ r ≤ 2R`. Proof: `Gauge.Duality.Stmt`, a partition of the plane into squares of side
`r`, `Flow.Displacement.Stmt` and Minkowski's inequality. -/
def Density.MassBall.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ p : ℝ, 1 ≤ p → ∃ C P₀ : ℝ, UnderInduction μ Q P₀ fun _ _ η R =>
      ∀ r ∈ Icc 1 (2 * R), ∀ x : Plane,
        ∫⁻ b : Drift, ENNReal.ofReal ((⨍ y in ball x r, density η b r y) ^ p) ∂μ ≤ ENNReal.ofReal C

/-- Lemma 10.3, the upper bound, Lemma "Moments of the density", §10.2, proof §10.2:
`𝔼[ρ_r(x)^p] ≤ g_r^{-B}` for `1 ≤ r ≤ 2R`. The density is positive and measurable in the drift.

Proof: `Density.UpperPoint.Stmt` with `3d = min(r, max(η⁻¹, g_R⁵ R))`, `Density.ThetaMoments.Stmt`,
`Density.MassBall.Stmt`, Hölder's inequality with four factors, `Density.Coupling.Stmt`. -/
def Density.PointUpper.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ p : ℝ, 1 ≤ p → ∃ B P₀ : ℝ, 0 < B ∧ UnderInduction μ Q P₀ fun _ _ η R =>
      ∀ r ∈ Icc 1 (2 * R), ∀ x : Plane,
        ∫⁻ b : Drift, ENNReal.ofReal (density η b r x ^ p) ∂μ ≤
          ENNReal.ofReal (coupling η Q r ^ (-B))

/-! ### The lower bound for the density -/

/-- Lemma 10.2 (ii), Lemma "Lower bound at a point", §10.1, proof §10.1: there is
`γ > 0` such that (a) if `η d ≤ c`, then `v ≥ γ` on `K'` for every field; (b) under `𝒮(R)` the event
`𝒲_d(x)` has probability at least `1 - C g_d^P`, for `1 ≤ d ≤ R`. (c) The event is determined by the
drift in `U = tubeDomain d x`. The numbers `γ`, `c` are universal.

Proof: §10.1. (a) Explicit radial functions and the chain of disks of (b); the paper
compares with the solution without a drift (difference V29). (b) A chain of disks,
Proposition 8.8 (ii) and (iii), `Good.Probability.Stmt`, `Flow.Running.Stmt`,
`Good.MaxPrinciple.Stmt`.
(c) `Killed.Local.Stmt`; `v` is continuous in `U`, so countably many points are enough. -/
def Density.LowerTube.Stmt : Prop :=
  ∃ γ c : ℝ, 0 < γ ∧ 0 < c ∧ c ≤ 1 ∧
    (∀ (η d : ℝ) (b : Plane → Plane) (x : Plane), 0 ≤ η → 0 < d → η * d ≤ c → Measurable b →
      (∀ x, ‖b x‖ ≤ 1) → ∀ y ∈ tubeStart d x, γ ≤ tubeTime η b d x y) ∧
    (∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
      ∃ C P₀ : ℝ, UnderInduction μ Q P₀ fun _ P η R => ∀ d ∈ Icc 1 R, ∀ x : Plane,
        μ (tubeEvent η γ d x)ᶜ ≤ ENNReal.ofReal (C * coupling η Q d ^ P)) ∧
    ∀ (η d : ℝ) (x : Plane), 0 ≤ η → 0 < d →
      MeasurableSet[Drift.sigma (tubeDomain d x)] (tubeEvent η γ d x)

/-- Lemma 10.2 (i), §10.1, proof §10.1, for each realization: if `v ≥ γ` on `K'` and
`Θ⁴ ≤ c (r/d)²` for `Θ = max(Θ_d(x), Θ_{8d}(x))`, then `ρ_r(x) ≥ c (d/r)² Θ⁻¹`. The number `c`
depends on `γ` only; it need not be the number in (ii).

Proof: §10.1, (10.5) and (10.6). `Good.Comparison.Stmt` in `B_{8d}(x)`,
`Killed.Order.Stmt` for `U ⊂ B_{8d}(x)`, `Density.Moser.Stmt` twice in `B_{8d}(x)`,
`Density.Theta.Stmt`, `Density.SmallHarnack.Stmt` (iii) for `𝖦* 1_{K'}` in `B_{3d}(x)`. -/
def Density.LowerPoint.Stmt : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (η r d Θ : ℝ) (b : Plane → Plane) (x : Plane), 0 < η →
    0 < r → 0 < d → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    (∀ y ∈ tubeStart d x, γ ≤ tubeTime η b d x y) →
    Θ = max (theta η b d x) (theta η b (8 * d) x) → Θ ^ 4 ≤ c * (r / d) ^ 2 →
      c * (d / r) ^ 2 * Θ⁻¹ ≤ density η b r x

/-- `u.s910.trials`, Step 2 of the proof of Lemma 10.3, §10.2. There is a measurable index
`J`, the first distance `d_J = 32^{-J} d_0` which succeeds, such that `ρ_r(x)⁻¹ ≤ C (32^J g_r⁻⁵)³`
(10.8) and `J = j` has probability at most `g_r^{-B} 32^{-4pj}`. For `R ≤ r ≤ 2R`; shorter
lengths are the case of a smaller `R`.

Proof: §10.2. `Density.LowerTube.Stmt`, `Density.LowerPoint.Stmt`, `Density.ThetaMoments.Stmt`
with the order `16p`, `Density.Theta.Stmt` (ii) and (iii), `Drift.Independent.Stmt` for the
rectangles. -/
def Density.Trials.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ p : ℝ, 1 ≤ p → ∃ B C P₀ : ℝ, 0 < B ∧ 0 < C ∧ UnderInduction μ Q P₀ fun _ _ η R =>
      ∀ r ∈ Icc R (2 * R), ∀ x : Plane, ∃ J : Drift → ℕ, Measurable J ∧
        (∀ b : Drift, (density η b r x)⁻¹ ≤ C * (32 ^ J b * coupling η Q r ^ (-5 : ℝ)) ^ 3) ∧
        ∀ j : ℕ, μ {b | J b = j} ≤
          ENNReal.ofReal (coupling η Q r ^ (-B) * 32 ^ (-(4 * p * j)))

/-- Lemma 10.3, the lower bound, §10.2, proof §10.2: `𝔼[ρ_r(x)^{-p}] ≤ g_r^{-B}` for
`1 ≤ r ≤ 2R`. Proof: §10.2, the sum over `j` of (10.8), from `Density.Trials.Stmt`;
`𝒮(R)` contains `𝒮(R')` for `1 ≤ R' ≤ R`, so `R ≤ r` can be assumed. -/
def Density.PointLower.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ p : ℝ, 1 ≤ p → ∃ B P₀ : ℝ, 0 < B ∧ UnderInduction μ Q P₀ fun _ _ η R =>
      ∀ r ∈ Icc 1 (2 * R), ∀ x : Plane,
        ∫⁻ b : Drift, ENNReal.ofReal (density η b r x ^ (-p)) ∂μ ≤
          ENNReal.ofReal (coupling η Q r ^ (-B))

end PlanarDrift
