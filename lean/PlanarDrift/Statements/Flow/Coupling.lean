module

public import PlanarDrift.Defs.FlowChain

/-! Subsection 7.6, the modified strength: the expansion, the pairings, and Proposition 7.10
(`u.s7.unfold`, `u.s7.orders`, Lemma 7.9 (ii), `u.s7.four`, (7.20), `u.s7.count`,
(2.7), `u.s7.riemann`; §7.6).

Notation: `R`, `R'` are the free bonds at `K ≤ K' ≤ 2K`, `lawBond μ K R D` is `𝖱̄`, `ε =
g^{49/100}`, `Z₀ = leadingStrength μ D`, and `Z̃ = modifiedStrength μ K R D`. The derivative `K∂_K`
is the difference between `K'` and `K`. The law is any `μ` with `IsDriftLaw μ Q`, and `Q` occurs in
no bound. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- `u.s7.unfold`, Step 1 of Proposition 7.10, §7.6: `Z̃` is the sum over the pairs of chains,
and all sums converge absolutely. A pair with `m+1` and `m'+1` corrections has the factor
`γ^{m+m'}`.

Proof: `Flow.SeriesMean.Stmt` for `linearField`, and `𝖣_z = 𝔼[𝖣_z] + 𝖣'_z`, which gives
`linearField = 𝖱̄ T x₁ + 𝖱̄ ∑ f_z` with the chains applied to `linearHat`; the first term is not
random. The sum over the cells unfolds `θ ∫ 𝖱̄`, `meanFunctional`, by stationarity
(`Flow.MeanCorrection.Stmt`). Convergence: `Flow.ClusterAll.Stmt`, `Flow.ChainBound.Stmt` and
`Flow.Isolated.Stmt`. -/
def Flow.Unfold.Stmt : Prop :=
  ∀ L : ℕ, ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ → IsRange L g σ K ℓ A →
    IsFreeBond σ K ℓ R → IsDriftLaw μ Q → IsCorrection ℓ A D →
    (∀ m m' : ℕ, Summable fun p : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ) =>
      cov[chainValue μ (lawBond μ K R D) D (meanFunctional K (lawBond μ K R D))
            (linearHat K (lawBond μ K R D) (∫ b, D b ∂μ) 0)
            (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ),
        chainValue μ (lawBond μ K R D) D (meanFunctional K (lawBond μ K R D))
            (linearHat K (lawBond μ K R D) (∫ b, D b ∂μ) 0) p.2; μ]) ∧
    HasSum (fun m : ℕ × ℕ =>
        (1 - (K ^ 2)⁻¹) ^ (m.1 + m.2) * strengthTerm μ K (lawBond μ K R D) D m.1 m.2)
      (modifiedStrength μ K R D)

/-- `u.s7.orders`, Step 2 of Proposition 7.10, §7.6: the sizes of the terms with `m + m' + 2`
corrections. (i) `|Z₀| ≤ Λε²`. (ii) Two corrections: `Z₀` up to `Λε³`, and the difference between
`K'` and `K` is at most `Λ ε³ K⁻²`. (iii) The same for three corrections, without the main term.
(iv) Four corrections: `Λ ε⁴ K`. (v) Five and more: `(Λ ε K)ⁿ`, with a constant which does not
depend on `n`, and `Λ ε⁵ K` if `n < 40`.

Proof: `Flow.Isolated.Stmt`, `Flow.ChainBound.Stmt`, `Flow.ClusterSum.Stmt`,
`Flow.ClusterAll.Stmt`. For (ii), (iii): there is one cluster, so all bonds have length at most
`3ℓ`; `Flow.MeanSum.Stmt` for the functional and `linearHat`, `Flow.MeanDot.Stmt` for the bond. -/
def Flow.Orders.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
    IsTwoLengths L g σ K K' ℓ A R R' → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |leadingStrength μ D| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 2 ∧
    (|strengthTerm μ K (lawBond μ K R D) D 0 0 - leadingStrength μ D| ≤
        logs C g * (g ^ (49 / 100 : ℝ)) ^ 3 ∧
      |strengthTerm μ K' (lawBond μ K' R' D) D 0 0 - strengthTerm μ K (lawBond μ K R D) D 0 0| ≤
        logs C g * (g ^ (49 / 100 : ℝ)) ^ 3 * (K ^ 2)⁻¹) ∧
    (∀ m m' : ℕ, m + m' = 1 →
      |strengthTerm μ K (lawBond μ K R D) D m m'| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 3 ∧
      |strengthTerm μ K' (lawBond μ K' R' D) D m m' - strengthTerm μ K (lawBond μ K R D) D m m'| ≤
        logs C g * (g ^ (49 / 100 : ℝ)) ^ 3 * (K ^ 2)⁻¹) ∧
    (∀ m m' : ℕ, m + m' = 2 →
      |strengthTerm μ K (lawBond μ K R D) D m m'| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 4 * K) ∧
    ∀ m m' : ℕ,
      |strengthTerm μ K (lawBond μ K R D) D m m'| ≤
        (logs C g * g ^ (49 / 100 : ℝ) * K) ^ (m + m' + 2) ∧
      (3 ≤ m + m' → m + m' < 38 →
        |strengthTerm μ K (lawBond μ K R D) D m m'| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 5 * K)

/-- `u.s7.four`, first part, §7.6, with Lemma 7.9 (i): for four corrections in two chains
the sum over the positions of each pairing converges absolutely, and the difference of
`strengthTerm` between `K'` and `K` is that of the sum over the pairings, except `AA|BB`, up to `Λ
ε⁴ K⁻²`.

Proof: the difference of a product is a sum of terms in which one factor is a difference: a bond
(`Flow.MeanDot.Stmt`), the functional or the function `linearHat` (`Flow.MeanSum.Stmt`). For each
of them `Flow.FourPairs.Stmt`. Convergence: `Flow.ClusterSum.Stmt`. -/
def Flow.FourDifference.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
    IsTwoLengths L g σ K K' ℓ A R R' → IsDriftLaw μ Q → IsCorrection ℓ A D →
    ∀ m m' : ℕ, m + m' = 2 →
      (∀ c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool, IsPairing c →
        Summable fun p : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ) => ∫ b, ∫ b',
          meanFunctional K (lawBond μ K R D)
              (chainAt (pairedAt μ D b b' (c ∘ Sum.inl)) (fun _ => lawBond μ K R D)
                (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ)
                (linearHat K (lawBond μ K R D) (∫ d, D d ∂μ) 0)) *
            meanFunctional K (lawBond μ K R D)
              (chainAt (pairedAt μ D b b' (c ∘ Sum.inr)) (fun _ => lawBond μ K R D) p.2
                (linearHat K (lawBond μ K R D) (∫ d, D d ∂μ) 0)) ∂μ ∂μ) ∧
      |(strengthTerm μ K' (lawBond μ K' R' D) D m m' - strengthTerm μ K (lawBond μ K R D) D m m') -
          ∑ᶠ (c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool) (_ : IsPairing c),
            (pairingTerm μ K' (lawBond μ K' R' D) D c - pairingTerm μ K (lawBond μ K R D) D c)| ≤
        logs C g * (g ^ (49 / 100 : ℝ)) ^ 4 * (K ^ 2)⁻¹

/-- Lemma 7.9 (ii) and `u.s7.four`, Step 3 of Proposition 7.10, §7.5 and §7.6: the
pairings `A|ABB`, `A|BBA` and their mirror images, in which two neighbours in a chain have the same
letter. The difference between `K'` and `K` is at most `Λ ε⁴ K⁻²`.

Proof: the pair `B` enters through the operator `𝖬 = ∑_y 𝔼[𝖣'_0 𝖱̄(-y) 𝖣'_y]`, which has norm at
most `Λ ε²`, a difference with the factor `K⁻²`, vanishes on constants and commutes with the
symmetries. In `A|ABB` the source `𝖬 x̂₁` is odd; in `A|BBA` the functional `⟨Ψ_0, 𝖬 ·⟩` vanishes
on constants. In both cases the sum of the bond over all positions is `Flow.MeanSum.Stmt` (i):
bounded by `Λ`, with a difference bounded by `Λ K⁻²`. The points of the two corrections `A` have
distance at most `ℓ`. -/
def Flow.FourShort.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
    IsTwoLengths L g σ K K' ℓ A R R' → IsDriftLaw μ Q → IsCorrection ℓ A D →
    ∀ m m' : ℕ, m + m' = 2 → ∀ c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool, IsPairing c →
      ¬IsLongPairing c →
      |pairingTerm μ K' (lawBond μ K' R' D) D c - pairingTerm μ K (lawBond μ K R D) D c| ≤
        logs C g * (g ^ (49 / 100 : ℝ)) ^ 4 * (K ^ 2)⁻¹

/-- (7.20), Step 4 of Proposition 7.10, §7.6: at a distance the mean bond is a derivative
of the kernel `G` of `(θ-σΔ)⁻¹`, up to constants and a small error; the same for the difference
between `K'` and `K`. The error has the factor `εK` where the paper has `ε|x|`, see
`Flow.MeanBond.Stmt`.

Proof: `Flow.MeanBond.Stmt`, `Flow.MeanDot.Stmt` (comparison of `𝖱̄` and the free bond) and
`Flow.FreeBond.Stmt` (Taylor's formula). -/
def Flow.LongBond.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (T : LocalSpace ℓ →L[ℝ] SourceSpace),
    g ≤ g₀ → IsTwoLengths L g σ K K' ℓ A R R' → IsMeanCorrection ℓ A T →
    ∀ (x : Fin 2 → ℤ) (u : SourceSpace), 4 * (ℓ : ℝ) < ‖latticePoint x‖ →
      (meanBond (1 - (K ^ 2)⁻¹) R T x u - ((1 - (K ^ 2)⁻¹) * u.integral) • ∑ j,
          freeSlope σ K j (latticePoint x) • LocalSpace.coord ℓ j).osc ≤
        logs C g * (g ^ (49 / 100 : ℝ) * K * Bg.weight 1 (1 / 10) (K + ℓ) x +
          Bg.weight 2 (1 / 10) (K + ℓ) x) * ‖u‖ ∧
      (meanBond (1 - (K' ^ 2)⁻¹) R' T x u - meanBond (1 - (K ^ 2)⁻¹) R T x u - u.integral • ∑ j,
          ((1 - (K' ^ 2)⁻¹) * freeSlope σ K' j (latticePoint x) -
            (1 - (K ^ 2)⁻¹) * freeSlope σ K j (latticePoint x)) • LocalSpace.coord ℓ j).osc ≤
        logs C g * (K ^ 2)⁻¹ * (g ^ (49 / 100 : ℝ) * K * (1 + ‖latticePoint x‖) + 1) *
          Bg.weight 0 (1 / 10) (K' + ℓ) x * ‖u‖

/-- (2.7), `u.s7.riemann` and the last symmetry in `u.s7.count`, Step 5 of Proposition 7.10,
§7.6, integrated in `log K`: the sum over the lattice points with `|x| > 10ℓ` of the
difference of `(∂_i G)²` between `K'` and `K` is `(4πσ²)⁻¹ log (K'/K)`, up to `C ℓ^C K⁻¹`, for `i =
1, 2`.

Proof: the integral over the plane is exact, by the formula for the derivative in `K`,
`∇Ġ = -(θ/σ) x G`, and `∫ yukawa² = (4πθ)⁻¹` (`Bg.YukawaMass.Stmt`; the paper uses the
divergence theorem, difference V22); the part
`|x| ≤ 10ℓ` of the integral and the difference of the sum and the integral: `Bg.YukawaDeriv.Stmt`.
-/
def Flow.LatticeGreen.Stmt : Prop :=
  ∃ C : ℕ, ∀ (σ K K' : ℝ) (ℓ : ℕ) (i : Fin 2), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' →
    K' ≤ 2 * K → 1 ≤ ℓ →
    Summable ({x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
      fun x => freeSlope σ K i (latticePoint x) ^ 2) ∧
    |∑' x, {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
        (fun x => freeSlope σ K' i (latticePoint x) ^ 2 - freeSlope σ K i (latticePoint x) ^ 2) x -
      (4 * Real.pi * σ ^ 2)⁻¹ * Real.log (K' / K)| ≤ C * (ℓ : ℝ) ^ C * K⁻¹

/-- `u.s7.count`, Steps 4 and 5 of Proposition 7.10, §7.6: the four pairings `AB|AB`, `AB|BA`,
`A|BAB`, `BAB|A`. The sum of their differences between `K'` and `K` is `-Z₀² (4πσ²)⁻¹ log (K'/K)`,
up to an error `Λ (ε⁴ K⁻¹ + ε⁵ K)`. (The paper has the error `Λ (ε⁴ K⁻¹ + ε⁵)`, §7.6; the factor
`K` is that of `Flow.LongBond.Stmt`.)

Proof: insert `Flow.LongBond.Stmt` for both bonds, and replace the functional by the integral and
`linearHat` by `x₁` (`Flow.MeanSum.Stmt`). The positions with `|x| ≤ 10ℓ` contribute at most `Λ ε⁴
K⁻²`. By the symmetries `∑_z 𝔼[∫𝖣'_0 x_i ∫𝖣'_z x_j] = Z₀ δ_ij`. `AB|AB` gives `|∇G|²`, and the
others give `∂₁G(x) ∂₁G(-x) = -(∂₁G)²` each. The sum over `x`: `Flow.LatticeGreen.Stmt` for `i = 1,
2`. -/
def Flow.FourLong.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
    IsTwoLengths L g σ K K' ℓ A R R' → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |(∑ᶠ (c : Fin 2 ⊕ Fin 2 → Bool) (_ : IsLongPairing (m := 1) (m' := 1) c),
          (pairingTerm (m := 1) (m' := 1) μ K' (lawBond μ K' R' D) D c -
            pairingTerm (m := 1) (m' := 1) μ K (lawBond μ K R D) D c)) +
        (∑ᶠ (c : Fin 1 ⊕ Fin 3 → Bool) (_ : IsLongPairing (m := 0) (m' := 2) c),
          (pairingTerm (m := 0) (m' := 2) μ K' (lawBond μ K' R' D) D c -
            pairingTerm (m := 0) (m' := 2) μ K (lawBond μ K R D) D c)) +
        (∑ᶠ (c : Fin 3 ⊕ Fin 1 → Bool) (_ : IsLongPairing (m := 2) (m' := 0) c),
          (pairingTerm (m := 2) (m' := 0) μ K' (lawBond μ K' R' D) D c -
            pairingTerm (m := 2) (m' := 0) μ K (lawBond μ K R D) D c)) +
        leadingStrength μ D ^ 2 / (4 * Real.pi * σ ^ 2) * Real.log (K' / K)| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 4 * K⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 5 * K)

/-- Proposition 7.10, Proposition "Coupling", §7.6: `|Z₀| ≤ Λ ε²`, `|Z̃ - Z₀| ≤ Λ (ε³ + ε⁴ K)
+ g³`, and between `K` and `K' ∈ [K, 2K]` the number `Z̃` decreases by `Z₀² (4πσ²)⁻¹ log (K'/K)`,
up to an error `Λ (ε³ K⁻² + ε⁴ K⁻¹ + ε⁵ K) + g³`. The number `Z₀` does not depend on `K`.

Proof: `Flow.Unfold.Stmt`, `Flow.Orders.Stmt`, `Flow.FourDifference.Stmt`, `Flow.FourShort.Stmt`,
`Flow.FourLong.Stmt`; the factors `γ^{m+m'}` change by at most `C (m+m') K⁻²`. -/
def Flow.Coupling.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
    IsTwoLengths L g σ K K' ℓ A R R' → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |leadingStrength μ D| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 2 ∧
    |modifiedStrength μ K R D - leadingStrength μ D| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 3 + (g ^ (49 / 100 : ℝ)) ^ 4 * K) + g ^ 3 ∧
    |modifiedStrength μ K' R' D - modifiedStrength μ K R D +
        leadingStrength μ D ^ 2 / (4 * Real.pi * σ ^ 2) * Real.log (K' / K)| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 3 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 4 * K⁻¹ +
        (g ^ (49 / 100 : ℝ)) ^ 5 * K) + g ^ 3

end PlanarDrift
