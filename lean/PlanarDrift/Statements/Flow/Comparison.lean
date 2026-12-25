module

public import PlanarDrift.Defs.FlowChain
public import PlanarDrift.Defs.Gauged
public import PlanarDrift.Defs.Running

/-! Subsection 7.7, the comparison of the modified quantities with those of the diffusion
((7.29), (7.30), (7.26), first part of (7.31),
Proposition 7.13; §7.7). Units of `s`, see `Defs/Flow.lean`. The derivatives,
§7.7, are not needed (difference V2).

For the resolvent `𝖯_θ`, `θ = K⁻²`, of the diffusion with the strength `a` let `v_i = 𝖯_θ x_i -
x_i` and `v = 𝖯_θ |x|² - |x|² - 4σK²`. The corresponding functions for `𝖯̃_θ` are `linearField` and
`squareField`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- (7.29), §7.7, for one field: if the cells of the square with side `ℓ+2` are
`δ₀`-good and `u ∈ H¹` solves `(θ+𝓛)u = θN` there, `0 ≤ θ ≤ 1`, with `|N| + |∇N| ≤ B`, then the
norm of `u` in `H^{9/10}` of the square with side `ℓ` is at most `C ℓ^C (‖u‖_{L²} + B)`.

Proof: `TK.Interior.Stmt` in `3□` for the unit cells `□`, with `Good.GaugePrimal.Stmt` and
`ρf = f + ∇·(f𝐞) - 𝐞·∇f` for `f = u`, `N`, as in `Flow.Decay.Stmt`; then `TK.CellSum.Stmt`. -/
def Flow.Regular.Stmt : Prop :=
  ∃ (δ₀ : ℝ) (C : ℕ), 0 < δ₀ ∧ ∀ (a σ θ B : ℝ) (b : Plane → Plane) (z : Plane) (ℓ : ℕ), 0 ≤ a →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → σ ∈ Icc (1 / 2 : ℝ) 2 → θ ∈ Icc (0 : ℝ) 1 → Odd ℓ → 3 ≤ ℓ →
    IsGoodCells a b σ δ₀ z (ℓ + 2) → ∀ (N u : Plane → ℝ) (p : Plane → Plane), ContDiff ℝ 1 N →
    (∀ x ∈ openSquare z (ℓ + 2), |N x| + ‖fderiv ℝ N x‖ ≤ B) → IsH1 (openSquare z (ℓ + 2)) u p →
    IsWeakDriftSol (openSquare z (ℓ + 2)) a b θ (fun x => θ * N x) u p →
      funNorm (1 / 10) z ℓ u p ≤ ENNReal.ofReal (C * (ℓ : ℝ) ^ C) *
        (eLpNorm u 2 (volume.restrict (openSquare z (ℓ + 2))) + ENNReal.ofReal B)

/-- (7.30), §7.7, for one field and the point `0`; the shift of the field gives
the other points. Let the cells of the square with side `ℓ+2` be `δ`-good with `ℓ^C δ ≤ 1`, `u ∈
H¹` a solution of `(θ+𝓛)u = θN` there, and let `u`, `N` be defined on the plane, with a finite
integral of `e^{-c|x|}(u²+N²)`. With `h = θN + (1-θ)u` the function `ω(u - 𝖧h)`, `𝖧 = (1-σΔ)⁻¹` in
the plane, is the correction `ω(𝖯^U - 𝖧^U)(h - ⨍_U h)` up to a source `f` whose norm is
exponentially small in `ℓ`.

Proof, §7.7: subtract a constant from `u` and `h`; `f = ω(w - w̄)` with `w = u - 𝖯^U h`,
`w̄ = 𝖧h - 𝖧^U h`, and `Flow.Decay.Stmt` for both; `Flow.Regular.Stmt`, `Flow.Patch.Stmt` and
`Flow.SpaceMaps.Stmt` (ii). The constant `c` is smaller than half of the rates in
`Flow.Decay.Stmt` and in the kernel of `𝖧`. -/
def Flow.Difference.Stmt : Prop :=
  ∃ (c : ℝ) (C : ℕ), 0 < c ∧ ∀ ω : Plane → ℝ, IsWindow ω → ∃ B : ℝ,
    ∀ (a σ δ θ : ℝ) (b : Plane → Plane) (ℓ : ℕ), 0 ≤ a → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    σ ∈ Icc (1 / 2 : ℝ) 2 → θ ∈ Icc (0 : ℝ) 1 → Odd ℓ → 3 ≤ ℓ → 0 ≤ δ → (ℓ : ℝ) ^ C * δ ≤ 1 →
    IsGoodCells a b σ δ 0 (ℓ + 2) →
    ∀ (N u : Plane → ℝ) (p : Plane → Plane) (S : ℝ), 0 ≤ S → ContDiff ℝ 1 N → Measurable u →
    (∀ x ∈ openSquare 0 (ℓ + 2), |N x| + ‖fderiv ℝ N x‖ ≤ S) →
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(c * ‖x‖)) * (u x ^ 2 + N x ^ 2)) ≤ ENNReal.ofReal (S ^ 2) →
    IsH1 (openSquare 0 (ℓ + 2)) u p →
    IsWeakDriftSol (openSquare 0 (ℓ + 2)) a b θ (fun x => θ * N x) u p →
    ∃ f : SourceSpace, ‖f‖ ≤ B * (ℓ : ℝ) ^ C * Real.exp (-(c * ℓ)) * S ∧
      ∀ h : Plane → ℝ, (∀ x, h x = θ * N x + (1 - θ) * u x) →
        f.fn =ᵐ[volume] fun x => ω x * (u x - ∫ y, σ⁻¹ * yukawa σ⁻¹ (x - y) * h y) -
          localDifference ω ℓ a σ b h x

/-- (7.26), §7.7, with the values of both polynomials: in the mean
square over the drift and the cell `□_0` the functions `𝖯_θ N` and `𝖯̃_θ N` differ by at most
`g^{20}`. For `D` one needs that it is the operator of the paper if the cells of `U_0` are good.
The number `κ` is universal; the probability `g^N` of a bad cell is small depending on nothing.

Proof. On the event that all cells in the square of side `8/g` are good: `v` has the norms of
`Flow.Regular.Stmt`, with `Flow.Moments.Stmt` for the mean square; multiply by a cut-off function
`φ` at the distance `1/g`; `(1-γ𝖧)(φv) = ∑ 𝖣_z(x_i + γφv) + ∑ f_z`, where `f_z` is exponentially
small in `ℓ` for `|z| ≤ 1/(2g)` by `Flow.Difference.Stmt`, and at most `Λ (K⁴ + |z|²)` elsewhere.
The data of `φv` are the solution of the equation in `Flow.Series.Stmt`, so by uniqueness `φv - ṽ`
is the series with the sources `f_z`. With `e^{-cℓ} ≤ g^{30}` and `K ≤ 3 g^{-1/3}` this is at most
`Λ g^{22}`. On the complement: Hölder's inequality, `Flow.Moments.Stmt` and `Flow.Modified.Stmt`
(i). -/
def Flow.Close.Stmt : Prop :=
  ∃ κ N : ℝ, ∀ ω : Plane → ℝ, IsWindow ω → ∀ L : ℕ, ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (a g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), 0 ≤ a → g ≤ g₀ → IsRange L g σ K ℓ A →
    κ * Real.log g⁻¹ ≤ ℓ → IsFreeBond σ K ℓ R → IsDriftLaw μ Q →
    IsAnchored μ a σ (g ^ (49 / 100 : ℝ)) (g ^ N) → IsCorrection ℓ A D →
    (∀ b : Drift, IsGoodCells a b σ (g ^ (49 / 100 : ℝ)) 0 ℓ → ∀ h,
      (D b h).fn =ᵐ[volume] localDifference ω ℓ a σ b h.fn) →
    (∀ i : Fin 2, ∫⁻ b : Drift, (∫⁻ x in openSquare 0 1,
        ‖resolventMean a b K (fun y => y i) x - x i - (linearField K R D i b 0).fn x‖ₑ ^ 2) ∂μ ≤
      ENNReal.ofReal (g ^ 40)) ∧
    ∫⁻ b : Drift, (∫⁻ x in openSquare 0 1,
        ‖resolventMean a b K (fun y => ‖y‖ ^ 2) x - ‖x‖ ^ 2 - 4 * σ * K ^ 2 -
          (squareField K R D b 0).fn x‖ₑ ^ 2) ∂μ ≤
      ENNReal.ofReal (g ^ 40)

/-- (7.31), §7.7, for the diffusion: the covariances of the cell averages of
`W_i = θ(x_i - 𝖯_θ x_i)` decay exponentially at the length `K²`. For the modified fields see
`Flow.Modified.Stmt`. Here only (P2) and the bound of the displacement are used.

Proof, §7.7: on the event that the particle does not leave the disk with radius `|z|/8` the
field is determined by the drift near the cell; `Flow.Moments.Stmt`, `Flow.Escape.Stmt`, the
Cauchy–Schwarz inequality, `Killed.Local.Stmt` and (P2). Measurability: `Model.Measurable.Stmt`. -/
def Flow.Far.Stmt : Prop :=
  ∃ δ₀ C c : ℝ, 0 < δ₀ ∧ 0 < c ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (a σ K : ℝ),
    0 ≤ a → σ ∈ Icc (1 / 2 : ℝ) 2 → FiniteRange μ → IsAnchored μ a σ δ₀ δ₀ → 1 ≤ K →
    ∀ (i : Fin 2) (z : Fin 2 → ℤ),
      (MemLp (fun b : Drift => ∫ x in openSquare (latticePoint z) 1,
        (x i - resolventMean a b K (fun y => y i) x)) 2 μ) ∧
      |cov[fun b : Drift => ∫ x in openSquare 0 1, (x i - resolventMean a b K (fun y => y i) x),
          fun b : Drift => ∫ x in openSquare (latticePoint z) 1,
            (x i - resolventMean a b K (fun y => y i) x); μ]| ≤
        C * K ^ 4 * Real.exp (-(c * ‖latticePoint z‖ / K ^ 2))

/-- Proposition 7.13, Proposition "Comparison", §7.7, the two values. If `g` is small
and bad cells have probability at most `g^N`, there are a side `ℓ` and a bound `A`, which depend on
`g` only, and corrections `D`, such that for all lengths `K ∈ [1, 3 g^{-1/3}]` the numbers `a² Q_K`
and `ā_K` of the diffusion are those of the modified operators up to `g³`. The corrections do not
depend on `K`, so the same `D` serves two lengths. Then `Flow.Coupling.Stmt` and
`Flow.Diffusivity.Stmt` apply with the number `L`.

Proof: `ℓ` is the smallest odd number above `max 3 (κ log g⁻¹)`, `A = B ℓ^C g^{49/100}` with
`Flow.Corrections.Stmt`; `Flow.Observables.Stmt`; `Flow.Close.Stmt` in every cell, by stationarity,
for the part `|z| ≤ g⁻²` of the sum of the covariances; `Flow.Far.Stmt` and `Flow.Modified.Stmt`
for the rest. -/
def Flow.Comparison.Stmt : Prop :=
  ∃ (L : ℕ) (N g₀ : ℝ), 0 < g₀ ∧ ∀ g ∈ Ioc 0 g₀, ∃ (ℓ : ℕ) (A : ℝ),
    (∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ K ∈ Icc 1 (3 * g ^ (-(1 / 3) : ℝ)), IsRange L g σ K ℓ A) ∧
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q a σ : ℝ), IsDriftLaw μ Q → 0 ≤ a →
      σ ∈ Icc (1 / 2 : ℝ) 2 → IsAnchored μ a σ (g ^ (49 / 100 : ℝ)) (g ^ N) →
      ∃ D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace, IsCorrection ℓ A D ∧
        ∀ K ∈ Icc 1 (3 * g ^ (-(1 / 3) : ℝ)), ∀ R, IsFreeBond σ K ℓ R →
          |a ^ 2 * runningStrength μ a K - modifiedStrength μ K R D| ≤ g ^ 3 ∧
          |runningDiffusivity μ a K - modifiedDiffusivity μ σ K R D| ≤ g ^ 3

end PlanarDrift
