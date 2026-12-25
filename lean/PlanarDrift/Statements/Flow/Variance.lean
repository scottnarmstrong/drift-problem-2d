module

public import PlanarDrift.Defs.FlowVariance
public import PlanarDrift.Defs.Induction

/-! Subsection 7.10, Proposition 7.14, §§7.9–7.10, for a law on the space of drifts: the
steps in units of `s` and the result `Flow.Variance.Stmt`. The particle is in
`Statements/Process/Variance.lean`.

**Route.** (7.38) is proved without fibers (difference V1): for the free bond the form is
`∫(1+γG)u (1+γG)u'`, and the kernel of `G²` is `K²/(4πσ)` up to `C|z|² log`, `Bg.YukawaSquare`; the
mean bond differs from the free one by the factor `εK`, `Flow.MeanBond`. So the error of
(7.38) is `Λ(εK³ + 1)` where the paper has `Λ(εK² + 1)`, and (7.37) has the error
`Λ(ε²K⁻² + ε³K)` where the paper has `Λ(ε²K⁻² + ε³ + ε⁴K)`. This suffices: `ε³K ≤ C g^{341/300}`,
and `341/300 > 11/10`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift

/-! ### Step 2: the bilinear form -/

/-- `cellProduct` is a bounded bilinear form, with norm at most `ℓ²`.

Proof: it is the integral over `□_0` of the product of the images under `LocalSpace.toLp`, which is
linear; `LocalSpace.norm_toLp_le`; the density of `squareMeasure 0 ℓ` is `ℓ⁻²`. Model:
`exists_mean` in `Proofs/Flow/Series/Data.lean`. -/
def Flow.CellProduct.Stmt : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ F : LocalSpace ℓ →L[ℝ] LocalSpace ℓ →L[ℝ] ℝ,
    (∀ w w', F w w' = cellProduct w w') ∧ ‖F‖ ≤ (ℓ : ℝ) ^ 2

/-- §7.10, the bound of `𝖡`, for any two bonds with the bounds of Lemma 7.6 (i). The series
over the cells converges absolutely, it is a bounded bilinear form, and its norm is at most `B B'
M²`, up to a power of `ℓ`.

Proof: `Flow.CellProduct.Stmt`, so the term `y` is at most
`ℓ² B B' ‖u‖ ‖u'‖ weight 0 (1/10) M y`; `Bg.LatticeSum`; `LinearMap.mkContinuous₂`. -/
def Flow.BondProduct.Stmt : Prop :=
  ∃ C : ℕ, ∀ (ℓ : ℕ) (M B B' : ℝ) (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ), 1 ≤ ℓ →
    1 ≤ M → IsBond B (1 / 10) M R → IsBond B' (1 / 10) M R' → ∀ x : Fin 2 → ℤ,
      (∀ u u', Summable fun y => cellProduct (R y u) (R' (y - x) u')) ∧
      ∃ F : SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ,
        (∀ u u', F u u' = bondProduct R R' x u u') ∧ ‖F‖ ≤ C * (ℓ : ℝ) ^ C * (B * B' * M ^ 2)

/-- (7.38), §7.10, for the free bond `1 + γG`: for sources at the distance at most `ℓ`,
`∫ (1+γG)u (1+γG)u' = K²/(4πσ) ∫u ∫u'` up to `C ℓ^C (1 + log K)`.

Proof: the sum over the cells is the integral over the plane. It is `∫uu' + 2γ ∫∫ G u u' + γ² ∫∫
(G*G) u u'`; the supports have a distance at most `C ℓ`; the first two terms are bounded by
`Bg.YukawaDeriv` (second clause), and `Bg.YukawaSquare` with `θ/σ` gives the third one, since
`σ⁻² (4πθ/σ)⁻¹ = K²/(4πσ)`; `|γ² - 1| ≤ 2K⁻²`. -/
def Flow.FreeProduct.Stmt : Prop :=
  ∃ C : ℕ, ∀ (σ K : ℝ) (ℓ : ℕ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ),
    σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → 3 ≤ ℓ → IsFreeBond σ K ℓ R →
    ∀ (x : Fin 2 → ℤ) (u u' : SourceSpace), ‖x‖ ≤ ℓ →
      |bondProduct R R x u u' - K ^ 2 / (4 * Real.pi * σ) * (u.integral * u'.integral)| ≤
        C * (ℓ : ℝ) ^ C * (1 + Real.log K) * (‖u‖ * ‖u'‖)

/-- Step 2 for the mean bond, §7.10: `𝖡` is a bilinear form with norm at most `ΛK²`, and
(7.38) holds with the error `Λ(εK³ + 1)`.

Assembly: `𝖡(𝖱̄,𝖱̄) - 𝖡(R,R) = 𝖡(𝖱̄ - R, 𝖱̄) + 𝖡(R, 𝖱̄ - R)`, with `Flow.BondProduct.Stmt`,
`Flow.FreeProduct.Stmt` and `Flow.MeanBond.Stmt`. -/
def Flow.MeanProduct.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (T : LocalSpace ℓ →L[ℝ] SourceSpace),
    g ≤ g₀ → IsRange L g σ K ℓ A → IsFreeBond σ K ℓ R → IsMeanCorrection ℓ A T →
    ∀ x : Fin 2 → ℤ,
      (∃ F : SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ,
        (∀ u u', F u u' = bondProduct (meanBond (1 - (K ^ 2)⁻¹) R T)
          (meanBond (1 - (K ^ 2)⁻¹) R T) x u u') ∧ ‖F‖ ≤ logs C g * K ^ 2) ∧
      ∀ u u' : SourceSpace, ‖x‖ ≤ ℓ →
        |bondProduct (meanBond (1 - (K ^ 2)⁻¹) R T) (meanBond (1 - (K ^ 2)⁻¹) R T) x u u' -
            K ^ 2 / (4 * Real.pi * σ) * (u.integral * u'.integral)| ≤
          logs C g * (g ^ (49 / 100 : ℝ) * K ^ 3 + 1) * (‖u‖ * ‖u'‖)

/-! ### Step 3: the sum over the chains -/

/-- §7.10, "the difference above also vanishes if no cluster contains elements of both chains":
the last clause of `Flow.Isolated.Stmt` for a bounded bilinear form `F` of two chains in place of a
product of two functionals.

Proof: as `Flow.Isolated.proof_of`, `Proofs/Flow/Clusters/Isolated.lean`, with the multilinear map
`X ↦ F (chain X h) (chain X h')` in place of `exists_prod_multilinear`. -/
def Flow.IsolatedProduct.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ (ℓ : ℕ) (A : ℝ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace), 1 ≤ ℓ → IsCorrection ℓ A D → ∀ (m m' : ℕ)
    (β : Fin m → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (β' : Fin m' → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (F : SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ)
    (h h' : LocalSpace ℓ) (z : Fin (m + 1) → Fin 2 → ℤ) (z' : Fin (m' + 1) → Fin 2 → ℤ),
    ¬NoIsolated ℓ (Sum.elim z z') ∨ ¬IsLinked ℓ z z' →
      ∫ b, F (chainAt (fun _ => centredAt μ D b) β z h)
          (chainAt (fun _ => centredAt μ D b) β' z' h') ∂μ =
        F (∫ b, chainAt (fun _ => centredAt μ D b) β z h ∂μ)
          (∫ b, chainAt (fun _ => centredAt μ D b) β' z' h' ∂μ)

/-- §7.10, "the sum over the translates unfolds the integral over `□_0`": the mean square of
the modified field, minus the square of its expectation, is the sum over the pairs of chains, and
all sums converge absolutely. The expectation of the field is the integral in `LocalSpace ℓ` of a
bounded strongly measurable function (`Flow.Modified.Stmt` (i)).

Proof: as `Flow.Unfold.proof_of` and `Setting.unfold_sum`, `Proofs/Flow/Unfold/{Sum,Unfold}.lean`,
with `cellProduct` in place of the product of two functionals: the field is a constant plus the
series over all chains (`FlowUnfold.hasSum_seriesSum`), a pair of chains is a pair which starts at
`0` and a translation `w`, and the sum over `w` is `bondProduct`. Here there is no sum over a second
cell. Both outer bonds decay, so the sum over all pairs of chains converges absolutely. Inputs:
`Flow.CellProduct.Stmt`, `Flow.BondProduct.Stmt`. -/
def Flow.SquareUnfold.Stmt : Prop :=
  ∀ L : ℕ, ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ → IsRange L g σ K ℓ A →
    IsFreeBond σ K ℓ R → IsDriftLaw μ Q → IsCorrection ℓ A D →
    (∀ m m' : ℕ, Summable (chainProduct (m := m) (m' := m') μ (lawBond μ K R D) D
      (linearHat K (lawBond μ K R D) (∫ b, D b ∂μ) 0))) ∧
    HasSum (fun m : ℕ × ℕ =>
        (1 - (K ^ 2)⁻¹) ^ (m.1 + m.2) * squareTerm μ K (lawBond μ K R D) D m.1 m.2)
      (modifiedSquare μ K R D - (K ^ 2)⁻¹ *
        cellProduct (∫ b, linearField K R D 0 b 0 ∂μ) (∫ b, linearField K R D 0 b 0 ∂μ))

/-- Step 1, §7.10: the expectation of the modified field is at most `Λε`.

Proof: the field is `𝖱̄𝖣̄x₁ + 𝖱̄∑_z f_z`, so its expectation at `0` is `∑_y 𝖱̄(y) (T x₁ + 𝔼[f_0])`
(`FlowUnfold.seriesSum_add_const`, `hasSum_seriesSum`, stationarity). The source `T x₁ + 𝔼[f_0]` is
odd: `T` and the law commute with `x ↦ -x`, and `𝖱̄` is even. By `Flow.MeanSum.Stmt` (first two
clauses) the sum is at most `Λ` times the norm of the source. This norm is at most `Λε`: for chains
with two and three corrections by the second clause of `Flow.ClusterSum.Stmt`, for four and more by
that of `Flow.ClusterAll.Stmt`, since `(ΛεK)⁴ ≤ ε`. -/
def Flow.SquareMean.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ → IsRange L g σ K ℓ A →
    IsFreeBond σ K ℓ R → IsDriftLaw μ Q → IsCorrection ℓ A D →
    ‖∫ b, linearField K R D 0 b 0 ∂μ‖ ≤ logs C g * g ^ (49 / 100 : ℝ)

/-- §7.10, the sizes of the terms with `m + m' + 2` corrections. Two corrections: `Z₀/(4πσ)` up
to `Λ(ε²K⁻² + ε³K)`; three: `Λε³`; four: `Λε⁴K`; five and more: `(ΛεK)ⁿ`, with a constant which does
not depend on `n`, and `Λε⁵K` if `n < 40`.

Proof: as `Flow.Orders.Stmt`, `Proofs/Flow/CouplingA/Orders.lean`, without the differences between
two lengths. A term is at most `2 K⁻² ‖F‖` times the norms of the two chains,
`Flow.ChainBound.Stmt`, with `‖F‖ ≤ ΛK²` by `Flow.MeanProduct.Stmt`; it vanishes by
`Flow.IsolatedProduct.Stmt`; the sums are `Flow.ClusterSum.Stmt` and `Flow.ClusterAll.Stmt`. For two
corrections: replace `x̂₁` by `x₁` (`Flow.MeanSum.Stmt` (iv)), then `Flow.MeanProduct.Stmt` for
points at the distance at most `ℓ`; the corrections are centred. -/
def Flow.SquareOrders.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ → IsRange L g σ K ℓ A →
    IsFreeBond σ K ℓ R → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |squareTerm μ K (lawBond μ K R D) D 0 0 - leadingStrength μ D / (4 * Real.pi * σ)| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 3 * K) ∧
    (∀ m m' : ℕ, m + m' = 1 →
      |squareTerm μ K (lawBond μ K R D) D m m'| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 3) ∧
    (∀ m m' : ℕ, m + m' = 2 →
      |squareTerm μ K (lawBond μ K R D) D m m'| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 4 * K) ∧
    ∀ m m' : ℕ,
      |squareTerm μ K (lawBond μ K R D) D m m'| ≤
        (logs C g * g ^ (49 / 100 : ℝ) * K) ^ (m + m' + 2) ∧
      (3 ≤ m + m' → m + m' < 38 →
        |squareTerm μ K (lawBond μ K R D) D m m'| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 5 * K)

/-- (7.37), §7.10, for the modified field and with `Z₀/(4πσ)` in place of `ā_r ĝ_r`.

Assembly from `Flow.SquareUnfold.Stmt`, `Flow.SquareMean.Stmt`, `Flow.SquareOrders.Stmt`
and `Flow.CellProduct.Stmt`. -/
def Flow.ModifiedSquare.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ → IsRange L g σ K ℓ A →
    IsFreeBond σ K ℓ R → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |modifiedSquare μ K R D - leadingStrength μ D / (4 * Real.pi * σ)| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 3 * K) + g ^ 3

/-! ### The diffusion -/

/-- §7.10, "by stationarity and isotropy the expectation in (7.35) is equal to
`2r²K²‖W₁‖²`": the integral which defines `meanSquare` is finite, and each component contributes one
half of it, also if `[0,1)²` is replaced by `□_0`.

Proof: `Resolvent.Law` for the finiteness (`FlowUnits.memLp_id`, `secondMom_le`), `Resolvent.Affine`
for the shift by `ℤ²` and for the symmetry `(x₁,x₂) ↦ (x₂,x₁)`, as in
`Proofs/Flow/Units/{Moments,Observables}.lean`; the components of the vector integral are the
integrals of the components. -/
def Flow.SquareObservables.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ a K : ℝ, 0 ≤ a →
    0 < K →
    ∫⁻ b : Drift, (∫⁻ x in unitCell, ‖resolventMean a b K (fun y => y) x - x‖ₑ ^ 2) ∂μ ≠ ∞ ∧
    ∀ i : Fin 2, ∫⁻ b : Drift, (∫⁻ x in openSquare 0 1,
        ‖resolventMean a b K (fun y => y i) x - x i‖ₑ ^ 2) ∂μ =
      ENNReal.ofReal (meanSquare μ a K / 2)

/-- The units of `s`, for an integer `s = n`: the mean square displacement at the length `K` of the
law of `b(n ·)` is that of `μ` at the length `Kn`, divided by `n²`.

Proof: as the clause on `runningDiffusivity` in `Flow.Units.proof_of`,
`Proofs/Flow/Units/Units.lean`. -/
def Flow.SquareUnits.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ n : ℕ, 1 ≤ n →
    ∀ η K : ℝ, 0 ≤ η → 0 < K →
      meanSquare (μ.map (Drift.dilate n)) (n * η) K = meanSquare μ η (K * n) / (n : ℝ) ^ 2

/-- `Flow.Comparison.Stmt` with a third value, §7.10: for the same corrections `D` the mean
square displacement of the diffusion is that of the modified field up to `g³`.

Proof: the proof of `Flow.Comparison.proof_of`, `Proofs/Flow/Comparison/Assembly.lean`, gives the
first two values. For the third one: `Flow.Close.Stmt` for `i = 0`, `Flow.SquareObservables.Stmt`,
the bound `ΛεK²` of the field in `Flow.Modified.Stmt` (i), and the inequality of Minkowski in
`L²(μ; L²(□_0))`. -/
def Flow.SquareComparison.Stmt : Prop :=
  ∃ (L : ℕ) (N g₀ : ℝ), 0 < g₀ ∧ ∀ g ∈ Ioc 0 g₀, ∃ (ℓ : ℕ) (A : ℝ),
    (∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ K ∈ Icc 1 (3 * g ^ (-(1 / 3) : ℝ)), IsRange L g σ K ℓ A) ∧
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q a σ : ℝ), IsDriftLaw μ Q → 0 ≤ a →
      σ ∈ Icc (1 / 2 : ℝ) 2 → IsAnchored μ a σ (g ^ (49 / 100 : ℝ)) (g ^ N) →
      ∃ D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace, IsCorrection ℓ A D ∧
        ∀ K ∈ Icc 1 (3 * g ^ (-(1 / 3) : ℝ)), ∀ R, IsFreeBond σ K ℓ R →
          |a ^ 2 * runningStrength μ a K - modifiedStrength μ K R D| ≤ g ^ 3 ∧
          |runningDiffusivity μ a K - modifiedDiffusivity μ σ K R D| ≤ g ^ 3 ∧
          |(K ^ 2)⁻¹ * meanSquare μ a K - 2 * modifiedSquare μ K R D| ≤ g ^ 3

/-- §7.10, the second moment is the sum of the variance and the square of the mean: the first
integral is finite, and `𝔼∫|𝐄ˣ[X] - x|² + 𝔼∫𝐄ˣ[|X - 𝐄ˣ[X]|²] = 4r²ā_r`.

Proof: for each `b` and `x` the identity for the probability measure `resolventLaw η b r x`, which
has a second moment (`FlowUnits.isProb_law`, `memLp_id`); `Model.Measurable` for the sum of the
integrals; `FlowUnits.secondMom_le` for the finiteness. -/
def Flow.VarianceSplit.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (η r : ℝ), 0 ≤ η → 0 < r →
    ∫⁻ b : Drift, (∫⁻ x in unitCell, ∫⁻ y, ‖y - resolventMean η b r (fun y => y) x‖ₑ ^ 2
      ∂(resolventLaw η b r x)) ∂μ ≠ ∞ ∧
    meanSquare μ η r + meanVariance μ η r = 4 * r ^ 2 * runningDiffusivity μ η r

/-! ### The result -/

/-- (7.35) and (7.36), §7.10, for one `η` and a law on the space of drifts. The
integrals are finite (`Flow.SquareObservables.Stmt`, `Flow.VarianceSplit.Stmt`). -/
def SpreadsOn (μ : Measure Drift) (Q η C ahom : ℝ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → coupling η Q r ^ (-(1 / 16) : ℝ) ≤ r →
    |meanSquare μ η r - 2 * ahom * coupling η Q r * r ^ 2| ≤
      C * coupling η Q r ^ (11 / 10 : ℝ) * r ^ 2 ∧
    |meanVariance μ η r - 4 * r ^ 2 * ahom * (1 + 3 / 2 * coupling η Q r)| ≤
      C * coupling η Q r ^ (11 / 10 : ℝ) * r ^ 2

/-- (7.35) with `ā_r ĝ_r` in place of `ahom g_r`, Step 4, §7.10. Units and exponents:
if `r ≥ g_r^{-1/3}`, then `s = ⌈g_r^{1/3} r⌉`; otherwise `s = 1`, and `K⁻² = r⁻² ≤ g_r^{1/8}`. The
largest errors are `Λ g^{341/300}` from `ε³K` and `Λ g^{221/200}` from `ε²K⁻²`.

Assembly from `Flow.SquareComparison.Stmt`, `Flow.ModifiedSquare.Stmt`, `Flow.SquareUnits.Stmt` and
the proved `Flow.Coupling`, `Flow.Diffusivity`, `Flow.Units`, `Flow.Anchor`, `Flow.Running`. -/
def Flow.SquareLeading.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀,
      (∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R) →
        ∀ r : ℝ, 1 ≤ r → coupling η Q r ^ (-(1 / 16) : ℝ) ≤ r →
          |meanSquare μ η r / r ^ 2 -
              2 * (runningDiffusivity μ η r * runningCoupling μ η r)| ≤
            coupling η Q r ^ (11 / 10 : ℝ)

/-- **Proposition 7.14**, "Mean displacement and variance", §7.10, for a law on the space
of drifts: if `𝒮(R)` holds for every `R ≥ 1`, and `ahom` is the limit of `ā_r`, then for
`r ≥ g_r^{-1/16}` both estimates hold. `C` depends on the law only.

Assembly from `Flow.SquareLeading.Stmt`, `Flow.VarianceSplit.Stmt` and the proved `Flow.Running`,
`Flow.Limit`. -/
def Flow.Variance.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, (∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R) →
        ∀ ahom : ℝ, Tendsto (runningDiffusivity μ η) atTop (𝓝 ahom) → SpreadsOn μ Q η C ahom

end PlanarDrift
