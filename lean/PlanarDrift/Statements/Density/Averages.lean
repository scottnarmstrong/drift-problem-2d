module

public import PlanarDrift.Defs.Density

/-! Subsections 10.3 and 10.4 (§§10.3–10.4): averages of the weighted drift, Lemma 10.4, and
the moments of the gauge at a point and in the Hölder norm, from which Proposition 4.9
follows. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift

/-! ### Averages of the weighted drift -/

/-- `u.s910.subdivision`, (10.12), Step 1, §10.3, for each field: the number
`𝖬_r(z)` is bounded by those of `C N²` squares of side `s = r/N`. The centres are `z + r ζ`,
`ζ ∈ Z`, with a finite set `Z` which depends on `N` only. `A` bounds all the numbers `𝖬_s`, and `M'`
the smaller one of any two at points with distance at least `10 s`; the paper takes the least such
numbers.

Proof: §10.3, a partition of unity (`Bg.LatticePartition.Stmt`), Hölder's inequality, and
`Density.AverageBound.Stmt` (i) at the length `s`. A family solution in `□_{3r}(z)` at the length
`r` with the parameter `θ` is one in `□_{3s}(z + rζ)` at the length `s` with `θ/N²`. The norms in
`L⁴` are finite by `Bg.H1Lp.Stmt`. -/
def Density.Subdivision.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∃ Z : Finset Plane, (Z.card : ℝ) ≤ C * N ^ 2 ∧
    (∀ ζ ∈ Z, ∀ i, |ζ i| ≤ 1 / 2) ∧
    ∀ (η r A M' : ℝ) (b : Plane → Plane) (z : Plane), 0 ≤ η → 0 < r → Measurable b →
      (∀ x, ‖b x‖ ≤ 1) → 0 ≤ M' → (∀ ζ ∈ Z, averageBound η b (r / N) (z + r • ζ) ≤ A) →
      (∀ ζ ∈ Z, ∀ ζ' ∈ Z, 10 / N ≤ dist ζ ζ' →
        min (averageBound η b (r / N) (z + r • ζ)) (averageBound η b (r / N) (z + r • ζ')) ≤ M') →
      averageBound η b r z ≤ C * (N : ℝ) ^ (-(1 / 2) : ℝ) * A + C * N * M'

/-- `u.s910.goodM`, (10.13), Step 2, §10.3: under `𝒮(R)`, `𝖬_r(z) > g_r^{-B}` with
probability at most `C g_r`, for `1 ≤ r ≤ R`.

Proof: §10.3. `Good.Probability.Stmt`, `Flow.Running.Stmt`, Lemma 6.2 (iii),
`Good.WeightedDrift` (Corollary 6.8), `Bg.H1Lp.Stmt` for `u ∈ L⁴`, `Density.PointLower.Stmt` with
the
order 4 and Markov's inequality. -/
def Density.GoodAverage.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ B C P₀ : ℝ, 0 < B ∧ UnderInduction μ Q P₀ fun _ _ η R => ∀ r ∈ Icc 1 R, ∀ z : Plane,
      μ {b : Drift | coupling η Q r ^ (-B) < averageBound η b r z} ≤
        ENNReal.ofReal (C * coupling η Q r)

/-- Lemma 10.4, Lemma "Averages of the weighted drift", §10.3, proof §10.3: under
`𝒮(R)`, `𝔼[𝖬_r(z)^p] ≤ g_r^{-B}` for `0 < r ≤ R`.

Proof: Step 3, §10.3, a recursion over the length from `Density.Subdivision.Stmt`,
`Density.GoodAverage.Stmt`, `Density.AverageBound.Stmt` (ii), (iv), and `Drift.Independent.Stmt` for
two distant squares. The supremum over `z` of the moments is finite by (10.11). -/
def Density.Averages.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ p : ℝ, 1 ≤ p → ∃ B P₀ : ℝ, 0 < B ∧ UnderInduction μ Q P₀ fun _ _ η R =>
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ z : Plane,
        ∫⁻ b : Drift, ENNReal.ofReal (averageBound η b r z ^ p) ∂μ ≤
          ENNReal.ofReal (coupling η Q r ^ (-B))

/-! ### The gauge -/

/-- `u.s910.kernel`, §10.4, for each field: `|r 𝐞_r(x)| + |k_r(x)|` is bounded by the sum over
the dyadic annuli `s = 2^k`, `k ∈ ℤ`, and over the squares of side `s' = min(s, r)/2` in the
annulus, of `e^{-s/(4r)} 𝖬_{s'}(z_i) (1 + ‖ρ_r‖)` with the norm of `L⁴(□_{3s'}(z_i))`. The centres
are `x + ζ`, `ζ ∈ Z k`, at most `C (1 + s/r)²` of them; the sets `Z k` depend on `r` only.

Proof: §10.4. (3.1), the kernel of `(1 - r²Δ)⁻¹` and its derivatives
(`Bg.YukawaDeriv.Stmt`), `Bg.DyadicPartition.Stmt`, `Bg.LatticePartition.Stmt`, and
`Density.AverageBound.Stmt` (i), (iii). -/
def Density.KernelSum.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∃ Z : ℤ → Finset Plane,
    (∀ k : ℤ, ((Z k).card : ℝ) ≤ C * (1 + 2 ^ k / r) ^ 2) ∧
    ∀ (η : ℝ) (b : Plane → Plane) (x : Plane), 0 < η → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
      ENNReal.ofReal (‖r • residual η b r x‖ + |stream η b r x|) ≤
        ENNReal.ofReal C * ∑' k : ℤ, ENNReal.ofReal (Real.exp (-(2 ^ k / (4 * r)))) *
          ∑ ζ ∈ Z k, ENNReal.ofReal (averageBound η b (min (2 ^ k) r / 2) (x + ζ)) *
            (1 + avgNorm 4 (x + ζ) (3 * (min (2 ^ k) r / 2)) (density η b r))

/-- `u.s910.gaugepoint`, §10.4: under `𝒮(R)`, `𝔼[|r 𝐞_r(x)|^p + |k_r(x)|^p] ≤ g_r^{-B}` for
`1 ≤ r ≤ 2R`. Proof: `Density.KernelSum.Stmt`, the inequalities of Minkowski and Cauchy–Schwarz,
`Density.PointUpper.Stmt` and `Density.Averages.Stmt` with the order `2p`, (10.11) for
`s < 1`, and `1 + log r ≤ g_r⁻¹` for the number of annuli. -/
def Density.PointGauge.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ p : ℝ, 1 ≤ p → ∃ B P₀ : ℝ, 0 < B ∧ UnderInduction μ Q P₀ fun _ _ η R =>
      ∀ r ∈ Icc 1 (2 * R), ∀ x : Plane,
        ∫⁻ b : Drift, (ENNReal.ofReal (‖r • residual η b r x‖ ^ p) +
            ENNReal.ofReal (|stream η b r x| ^ p)) ∂μ ≤
          ENNReal.ofReal (coupling η Q r ^ (-B))

/-- `u.s910.hoelder`, §10.4, for each field: for `q ≥ 200`, the normalized norm of `r 𝐞_r` in
`C^{.99}(□)` is at most `C(q)` times the normalized norms of `r 𝐞_r`, `ρ_r - 1` and `k_r` in
`L^q(2□)`. The square has the side `r` and any centre.

Proof: the paper uses the interior estimate of Calderón and Zygmund and Morrey's inequality for
`Δ𝐞 = ∇(ρ - 1) + J∇k`. Here: cut off `r 𝐞_r` between `□` and `2□` and apply `Bg.FieldHolder.Stmt`,
since in units of `r` its divergence is `ρ_r - 1` and its curl is `k_r`; `1 - 2/q ≥.99`. -/
def Density.ResidualHolder.Stmt : Prop :=
  ∀ q : ℝ, 200 ≤ q → ∃ C : ℝ, ∀ (η r : ℝ) (b : Drift) (z : Plane), 0 < η → 0 < r →
    residualNorm η r z b ≤ ENNReal.ofReal C *
      (avgNorm (ENNReal.ofReal q) z (2 * r) (fun y => r • residual η b r y) +
        avgNorm (ENNReal.ofReal q) z (2 * r) (fun y => density η b r y - 1) +
        avgNorm (ENNReal.ofReal q) z (2 * r) (stream η b r))

end PlanarDrift
