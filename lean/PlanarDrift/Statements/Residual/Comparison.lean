module

public import PlanarDrift.Defs.Residual

/-! Section 11, change of the length and comparison with a shorter length: Lemmas Lemma 11.1,
Lemma 11.5 and Lemma 11.6, §§11.1–11.3. All statements are deterministic, and all constants
are universal: they depend neither on `δ`, `N`, `P`, `η`, nor on the lengths, the square or the
drifts. The law `μ` occurs only through the numbers `ā_s` and `g_s`.

**Units** of `s` with the origin at `X`, the centre of the square: `ρ^♯ = rescale X s (density η d
s)`, `k^♯ = rescale X s (stream η d s)`, `𝐞^♯ = rescale X s (s • residual η d s)`, and `χ =
densityQuotient`. `V` is the square with centre `y` and side `1`, and `2V`, `3V` are `openSquare y
2`, `openSquare y 3`. The number `W = ‖χ-1‖_{L²(3V)} + (1-θ)δ` of §11.3 is `M + (1 - (s/r)²) δ` for
any upper bound `M` of the norm; the norm is normalized, which changes a constant.

**Integrability.** `ρ_r`, `1/ρ_r`, `k_r`, `𝐞_r` are continuous, and bounded on the plane for each
drift, and `ρ_r`, `k_r` are in `H¹_loc` (part Model, §6.1). So all integrals below, over compact
supports, converge. The gradient `p` of `χ` is determined almost everywhere; it exists by
`Residual.Identity`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-! ### Change of the length -/

/-- Lemma 11.1, (11.1), §11.1, proof §11.1: `𝓑𝐞_r = 𝐟_r = 𝐞_r - σ∇ρ_r - J∇k_r`, tested
with fields of class `C²`; the first equation in units of `r`, the second in any unit `S`. Here `∫
∇·φ = 0`, so that `ρ_r - 1` may replace `ρ_r`.

Inputs: (3.1), (3.4) and (3.3) of Lemma 3.1, in weak form. -/
def Residual.Flux.Stmt : Prop :=
  ∀ (η r σ : ℝ) (b : Drift) (z : Plane) (φ : Plane → Plane), 0 < η → 0 < r → ContDiff ℝ 2 φ →
    HasCompactSupport φ →
    ∫ y, ⟪rescale z r (r • residual η b r) y, resolventOp σ φ y⟫ = rhsPair η b r σ z r φ ∧
    ∀ S : ℝ, 0 < S → rhsPair η b r σ z S φ =
      ∫ y, (⟪rescale z S (S • residual η b r) y, φ y⟫ +
        σ * (rescale z S (density η b r) y - 1) * divergence φ y +
        rescale z S (stream η b r) y * curl φ y)

/-- Lemma 11.1, (11.2), §11.1, in the form of §11.1: for two drifts `b`, `d` which
are equal in an open set `U`, and for two lengths `r`, `s`, the difference of `𝐟_r` for `b` and
`𝐟_s` for `d` is, in `U`, the right side of (11.2) with `χ = ρ_r(b) / ρ_s(d)`. The unit is
any `S > 0` and the origin any `z`. The first part says that `χ` is in `H¹_loc`.

Inputs: (3.4) for both drifts, the product and quotient rules in `H¹` (`Bg.H1Mul`,
`Bg.H1Div`). -/
def Residual.Identity.Stmt : Prop :=
  ∀ (η r s S : ℝ) (b d : Drift) (z : Plane), 0 < η → 0 < r → 0 < s → 0 < S →
    ∃ p : Plane → Plane,
      IsH1Loc univ (rescale z S fun y => density η b r y / density η d s y) p ∧
      ∀ (σ : ℝ) (U : Set Plane) (φ : Plane → Plane), IsOpen U → Drift.AgreeOn U b d →
        ContDiff ℝ 2 φ → HasCompactSupport φ → (∀ y ∈ tsupport φ, z + S • y ∈ U) →
        rhsPair η b r σ z S φ - rhsPair η d s σ z S φ =
          identityPair (rescale z S (density η d s)) (rescale z S (stream η d s))
            (rescale z S (S • residual η d s)) σ
            (rescale z S fun y => density η b r y / density η d s y) p φ

/-! ### The quotient of two densities -/

/-- The equation of `χ - 1`, §11.3 (part of `u.CU.matched`): (6.4) for the gauge of `d`
at the length `s`, in units of `s`, with `λ = 1`, in an open set where the two drifts are equal.
With `θ = (s/r)²`, `c₁ = 1-θ`, `c₂ = θ`, `c₃ = -θ` and `𝐠 = (1-θ) 𝐞^♯`. The transposed field is
`(ρ^♯, -k^♯)`. -/
def Residual.QuotientEquation.Stmt : Prop :=
  ∀ (η r s : ℝ) (b d : Drift) (X : Plane) (U V : Set Plane) (p : Plane → Plane),
    0 < η → 0 < s → s ≤ r → IsOpen U → Drift.AgreeOn U b d → IsOpen V → Bornology.IsBounded V →
    (∀ y ∈ V, X + s • y ∈ U) → IsH1 V (densityQuotient η b d r s X) p →
      IsPerturbedSol V (rescale X s (density η d s)) (-rescale X s (stream η d s))
        (rescale X s (s • residual η d s)) (1 - (s / r) ^ 2) ((s / r) ^ 2) (-(s / r) ^ 2)
        ((1 - (s / r) ^ 2) • rescale X s (s • residual η d s))
        (fun y => densityQuotient η b d r s X y - 1) p

/-- `u.CU.matched`: the first bound in Lemma 11.5 (i), `sup_{2V} |χ-1| ≤ CW`, §11.3, and
(11.6), §11.3, proof §11.3. `V` has the centre `y`, and `3V` lies in the halo.

Inputs: `Residual.QuotientEquation`; Lemma 6.2 (iii) for the excess of `3V`; Proposition 6.7 for
the field `(ρ^♯, -k^♯)`, with the square `3V` and `K = 1`. The norm of `C^{1/8}(3V)` of `𝐞^♯` is at
most `Cδ` by `𝒢(□)`, and it bounds the norm of `H^{1/10}`. -/
def Residual.Matched.Stmt : Prop :=
  ∃ δ₁ C : ℝ, 0 < δ₁ ∧ 0 < C ∧ ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s r : ℝ) (X : Plane)
    (b d : Drift), QuotientSetting μ Q η P N δ s r X b d → δ ≤ δ₁ →
    ∀ (y : Plane) (p : Plane → Plane) (M : ℝ), openSquare y 3 ⊆ openSquare 0 N →
      IsH1 (openSquare y 3) (densityQuotient η b d r s X) p → 0 ≤ M →
      avgNorm 2 y 3 (fun u => densityQuotient η b d r s X u - 1) ≤ ENNReal.ofReal M →
      (∀ u ∈ openSquare y 2,
        |densityQuotient η b d r s X u - 1| ≤ C * (M + (1 - (s / r) ^ 2) * δ)) ∧
      negNorm (1 / 10) y 2 p ≤ ENNReal.ofReal (C * (M + (1 - (s / r) ^ 2) * δ)) ∧
      negNorm (1 / 10) y 2 (fun u =>
          flux (rescale X s (density η d s)) (-rescale X s (stream η d s)) p u -
            runningDiffusivity μ η s • p u) ≤
        ENNReal.ofReal (C * δ * (M + (1 - (s / r) ^ 2) * δ))

/-- `u.CU.meanvalue`, §11.3: the mean value formula for `Δv = κ v`, `0 ≤ κ ≤ 2` (`κ = θ /
ā_s`). There is a function `Φ ≥ 0` in `C 𝒯_1(0)` with `∫ Φ ≤ 1`, and `∫ Φ ≤ 1 - 2c` if `κ ≥ 1/2`
(which holds for `θ = 1`), such that `v(y) = ∫ v Φ(· - y)` for all solutions in `B_1(y)`.

Proof: as in the paper with circular means, or without Bessel functions: `v(x₁,x₂) cos(√κ x₃)` is
harmonic in three variables, and a smooth radial average of it gives such a `Φ`, since `√κ < π/2`.
-/
def Residual.MeanValue.Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ κ ∈ Icc (0 : ℝ) 2, ∃ Φ : Plane → ℝ, (∀ u, 0 ≤ Φ u) ∧
    IsTestAt 1 0 (fun u => C⁻¹ * Φ u) ∧ ∫ u, Φ u ≤ 1 ∧ (1 / 2 ≤ κ → ∫ u, Φ u ≤ 1 - 2 * c) ∧
    ∀ (y : Plane) (v : Plane → ℝ), ContDiffOn ℝ 2 v (Metric.ball y 1) →
      (∀ u ∈ Metric.ball y 1, Laplacian.laplacian v u = κ * v u) → v y = ∫ u, v u * Φ (u - y)

/-- Lemma 11.5 (i), second bound, §11.3, proof §11.3; the first bound is in
`Residual.Matched`. `Φ` is nonnegative and in `C 𝒯_1(y)`, `∫ Φ ≤ 1`, and `∫ Φ ≤ 1 - 2c` if `θ = 1`,
that is, `r = s`.

Inputs: `Residual.QuotientEquation`, Proposition 6.9 (a solution `v` of `ā_s Δv = θv` in `2V` close
to
`χ - 1`), `Residual.MeanValue`. -/
def Residual.QuotientMean.Stmt : Prop :=
  ∃ δ₁ C c : ℝ, 0 < δ₁ ∧ 0 < C ∧ 0 < c ∧ ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s r : ℝ)
    (X : Plane) (b d : Drift), QuotientSetting μ Q η P N δ s r X b d → δ ≤ δ₁ →
    ∀ (y : Plane) (M : ℝ), openSquare y 3 ⊆ openSquare 0 N → 0 ≤ M →
      avgNorm 2 y 3 (fun u => densityQuotient η b d r s X u - 1) ≤ ENNReal.ofReal M →
      ∃ Φ : Plane → ℝ, (∀ u, 0 ≤ Φ u) ∧ IsTestAt 1 y (fun u => C⁻¹ * Φ u) ∧ ∫ u, Φ u ≤ 1 ∧
        (r = s → ∫ u, Φ u ≤ 1 - 2 * c) ∧
        |densityQuotient η b d r s X y - 1 - ∫ u, (densityQuotient η b d r s X u - 1) * Φ u| ≤
          C * δ * (M + (1 - (s / r) ^ 2))

/-- Lemma 11.5 (ii), §11.3, proof §11.3: for `ψ ∈ C_c^1(2V)` with `‖ψ‖_{C¹} ≤ B`, the
integrals of `(χ-1)(ρ^♯-1)ψ` and `(χ-1)k^♯ψ` are at most `CδWB`.

Inputs: `ρ^♯-1 = ∇·𝐞^♯`, `k^♯ = curl 𝐞^♯`, `Residual.Matched`, and the product of `ψ` and `𝐞^♯` in
`H^{1/10}(2V)`. -/
def Residual.QuotientProducts.Stmt : Prop :=
  ∃ δ₁ C : ℝ, 0 < δ₁ ∧ 0 < C ∧ ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s r : ℝ) (X : Plane)
    (b d : Drift), QuotientSetting μ Q η P N δ s r X b d → δ ≤ δ₁ →
    ∀ (y : Plane) (M : ℝ), openSquare y 3 ⊆ openSquare 0 N → 0 ≤ M →
      avgNorm 2 y 3 (fun u => densityQuotient η b d r s X u - 1) ≤ ENNReal.ofReal M →
      ∀ (ψ : Plane → ℝ) (B : ℝ), IsCkTest 1 1 (openSquare y 2) B ψ →
        |∫ u, (densityQuotient η b d r s X u - 1) * (rescale X s (density η d s) u - 1) * ψ u| ≤
            C * δ * (M + (1 - (s / r) ^ 2) * δ) * B ∧
          |∫ u, (densityQuotient η b d r s X u - 1) * rescale X s (stream η d s) u * ψ u| ≤
            C * δ * (M + (1 - (s / r) ^ 2) * δ) * B

/-- Lemma 11.5 (iii), §11.3, proof §11.3: the integral of `φ ∈ C_c^2(2V; ℝ²)`, `‖φ‖_{C²} ≤
B`, against the right side of (11.2) is at most `C (δ + |ā_s-σ|) W B`.

Inputs: `Residual.Matched`, `Residual.QuotientProducts` for the derivatives of `φ`. -/
def Residual.QuotientField.Stmt : Prop :=
  ∃ δ₁ C : ℝ, 0 < δ₁ ∧ 0 < C ∧ ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s r : ℝ) (X : Plane)
    (b d : Drift), QuotientSetting μ Q η P N δ s r X b d → δ ≤ δ₁ →
    ∀ (y : Plane) (p : Plane → Plane) (M : ℝ), openSquare y 3 ⊆ openSquare 0 N →
      IsH1 (openSquare y 3) (densityQuotient η b d r s X) p → 0 ≤ M →
      avgNorm 2 y 3 (fun u => densityQuotient η b d r s X u - 1) ≤ ENNReal.ofReal M →
      ∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ (φ : Plane → Plane) (B : ℝ),
        IsCkTest 2 1 (openSquare y 2) B φ →
        |identityPair (rescale X s (density η d s)) (rescale X s (stream η d s))
            (rescale X s (s • residual η d s)) σ (densityQuotient η b d r s X) p φ| ≤
          C * (δ + |runningDiffusivity μ η s - σ|) * (M + (1 - (s / r) ^ 2) * δ) * B

/-! ### Comparison with a shorter length -/

/-- `u.CU.alpha`, §11.3: `sup_{(-4,4)²} |χ-1| ≤ C (D + δ)`.

Proof: with `α_j = sup_{(-j,j)²} |χ-1|`, one step gives `α_j ≤ α_{j+2}/2 + C(D+δ)`, from
`Residual.QuotientMean`, `Residual.QuotientProducts` with `ψ = Φ`, and (11.8). After `⌊N/8⌋` steps
the last square is still in the halo, since `N ≥ 24`, and there the crude bound is `CN(1 + ‖ρ_r‖
g_s^{-P})`. The factor `2^{-N/8} N g_s^{-P}` is at most `C e^{-N/16}`, because `(log 2)/8 - 1/16 >
1/100`. -/
def Residual.Alpha.Stmt : Prop :=
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s r : ℝ) (X : Plane)
    (b d : Drift) (D : ℝ), ComparisonSetting μ Q η P N δ s r X b d D → δ ≤ δ₀ →
    ∀ u ∈ openSquare 0 8, |densityQuotient η b d r s X u - 1| ≤ C * (D + δ)

/-- Lemma 11.6 (i), (11.7), §11.3, proof §11.3. The square has the centre `X =
r x` and the side `s = τ r`, and `τ 𝐟(x + τ ·)` is `𝐟_r` in units of `s` with the origin at `X`.

Inputs: `Residual.Flux` for `d` at the length `s`, `Residual.Identity` with `U` the halo,
`Residual.Alpha`, `Residual.QuotientField` for the pieces of `φ` in a partition of unity by squares
`2V`, `3V ⊆ (-4,4)²`. -/
def Residual.ComparisonField.Stmt : Prop :=
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s r : ℝ) (X : Plane)
    (b d : Drift) (D : ℝ), ComparisonSetting μ Q η P N δ s r X b d D → δ ≤ δ₀ →
    ∀ σ ∈ Icc (1 / 2 : ℝ) 2, |runningDiffusivity μ η s - σ| ≤ δ →
    ∀ φ : Plane → Plane, IsTestAt 2 0 φ →
      |rhsPair η b r σ X s φ - ∫ y, ⟪rescale X s (s • residual η d s) y, resolventOp σ φ y⟫| ≤
        C * δ * (D + δ)

/-- Lemma 11.6 (ii), §11.3, proof §11.3: `|∫ 𝐟·φ| ≤ Cτδ(1+D)` for `φ ∈ 𝒯_{2τ}(x)`, where `𝐟` is
in units of `r`. From (i) for `φ(x + τ ·)`, `|𝐞^♯| ≤ δ`, and a change of variables. -/
def Residual.ComparisonSize.Stmt : Prop :=
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ τ r : ℝ) (x : Plane)
    (b d : Drift) (D : ℝ), ComparisonSetting μ Q η P N δ (τ * r) r (r • x) b d D → δ ≤ δ₀ →
    ∀ σ ∈ Icc (1 / 2 : ℝ) 2, |runningDiffusivity μ η (τ * r) - σ| ≤ δ →
    ∀ φ : Plane → Plane, IsTestAt (2 * τ) x φ → |rhsPair η b r σ 0 r φ| ≤ C * τ * δ * (1 + D)

/-- Lemma 11.6 (iii), §11.3, proof §11.3: `ρ_r ≤ C(1+D) ρ^♯` in the square with centre `X` and
side `2s`. It is used at §11.5 for the drift `b` as its own completion. -/
def Residual.ComparisonDensity.Stmt : Prop :=
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s r : ℝ) (X : Plane)
    (b d : Drift) (D : ℝ), ComparisonSetting μ Q η P N δ s r X b d D → δ ≤ δ₀ →
    ∀ y ∈ openSquare X (2 * s), density η b r y ≤ C * (1 + D) * density η d s y

/-- `u.CU.unique`, (11.9), §11.4: the drift in the halo determines the residual near the
centre of a good square. If `𝒢(□)` holds for two drifts `b`, `d` which are equal in the halo, then
the integrals of `s𝐞_s` of the two drifts against `𝓑φ`, in units of `s`, differ by at most `g_s^{2P}
‖φ‖_{C²}`, for `φ ∈ C_c^2((-2,2)²)`. The paper has `g^P` with `g = g_r`, and `g_s ≤ 2g`; the
constant in `N` is large.

Proof: `r = s`, `θ = 1`. By `Residual.QuotientMean` and `Residual.Matched` the suprema `α_j` satisfy
`α_j ≤ (1-c) α_{j+2}`; the bounds of `L⁴` in `𝒢(□)` for both drifts start the iteration; then
`Residual.Flux`, `Residual.Identity` and `Residual.QuotientField`. -/
def Residual.Unique.Stmt : Prop :=
  ∃ δ₁ C₁ : ℝ, 0 < δ₁ ∧ 0 < C₁ ∧ ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s : ℝ) (X : Plane)
    (b d : Drift), QuotientSetting μ Q η P N δ s s X b d → IsGoodHalo μ Q η P N δ s X b → δ ≤ δ₁ →
    0 < coupling η Q s → coupling η Q s ≤ 1 → 0 ≤ P →
    C₁ * (1 + P * Real.log (coupling η Q s)⁻¹) ≤ N →
    ∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ (φ : Plane → Plane) (B : ℝ), IsCkTest 2 1 (openSquare 0 4) B φ →
      |(∫ y, ⟪rescale X s (s • residual η b s) y, resolventOp σ φ y⟫) -
          ∫ y, ⟪rescale X s (s • residual η d s) y, resolventOp σ φ y⟫| ≤
        coupling η Q s ^ (2 * P) * B

end PlanarDrift
