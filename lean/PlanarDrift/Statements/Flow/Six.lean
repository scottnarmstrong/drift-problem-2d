module

public import PlanarDrift.Defs.FlowThree

/-! Subsection 7.6, Step 3 of the proof of Proposition 7.11, §7.6: five and six corrections.

`Flow.SecondOrders.Stmt` bounds their sums by `Λ ε⁵ K²`, from the number of clusters alone. The
expansion to the next order needs `Λ ε⁵ K`. The corrections are divided into two or three blocks.
If the blocks are consecutive, then the singular part of the sum vanishes; otherwise the bonds
between the blocks contain a cycle, and one sum over the positions is only logarithmic. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- §7.6: the sum over the positions in `diffusivityBlocks` converges absolutely, for every number
of corrections and every division into blocks, and so does the expectation of each term. So the
numbers `diffusivityBlocks` in the four statements below are the sums of the paper.

Proof: `|secondMoment S w| ≤ Λ (1+|w|)` times the norm of `S`, up to constants,
`Flow.ChainBound.Stmt`, and the exponential decay of the weights of the bonds. -/
def Flow.BlocksSummable.Stmt : Prop :=
  ∀ L : ℕ, ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ → IsRange L g σ K ℓ A →
    IsFreeBond σ K ℓ R → IsDriftLaw μ Q → IsCorrection ℓ A D →
    ∀ (n m : ℕ) (c : Fin (m + 1) → Fin n),
      (∀ p : Fin m → Fin 2 → ℤ, Integrable (fun b : Fin n → Drift =>
        secondMoment K (lawBond μ K R D) (∫ d, D d ∂μ)
          (chainAt (fun j => centredAt μ D (b (c j))) (fun _ => lawBond μ K R D)
            (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ))
          ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))) (Measure.pi fun _ => μ)) ∧
      Summable fun p : Fin m → Fin 2 → ℤ => ∫ b : Fin n → Drift,
        secondMoment K (lawBond μ K R D) (∫ d, D d ∂μ)
          (chainAt (fun j => centredAt μ D (b (c j))) (fun _ => lawBond μ K R D)
            (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ))
          ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m)) ∂(Measure.pi fun _ => μ)

/-- §7.6, `m = 5`: the term with five corrections is the sum over the divisions into a pair and a
triple, up to `Λ ε⁵`.

Proof: as `Flow.FourChain.Stmt`. Without an isolated point there are one or two clusters. If there
are two, they are a pair and a triple, and by (P2) the expectation is `𝔼'` for this division, while
`𝔼'` vanishes for all others (`Bg.IndepCopy.Stmt`). If there is one, all bonds are at most `5ℓ`. -/
def Flow.FiveBlocks.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ → IsRange L g σ K ℓ A →
    IsFreeBond σ K ℓ R → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |diffusivityTerm μ K (lawBond μ K R D) D 4 -
        ∑ᶠ (c : Fin 5 → Fin 2) (_ : IsFiveBlocks c),
          diffusivityBlocks μ K (lawBond μ K R D) D c| ≤
      logs C g * (g ^ (49 / 100 : ℝ)) ^ 5

/-- §7.6, `m = 6`: the term with six corrections is the sum over the divisions into three pairs,
up to `Λ ε⁶ K²`.

Proof: with three clusters the expectation is `𝔼'` for the division given by the clusters, and `𝔼'`
vanishes for all others. The positions with at most two clusters contribute at most `Λ ε⁶ K²` to
each of the terms: one bond between the clusters with the factor `1 + |z_m|` gives `K²`. -/
def Flow.SixBlocks.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ → IsRange L g σ K ℓ A →
    IsFreeBond σ K ℓ R → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |diffusivityTerm μ K (lawBond μ K R D) D 5 -
        ∑ᶠ (c : Fin 6 → Fin 3) (_ : IsSixBlocks c),
          diffusivityBlocks μ K (lawBond μ K R D) D c| ≤
      logs C g * (g ^ (49 / 100 : ℝ)) ^ 6 * K ^ 2

/-- §7.6: divisions with a block which is not consecutive, `Λ ε⁵` for five corrections and
`Λ ε⁶ K²` for six.

Proof: `|secondMoment S w| ≤ Λ (1+|w|)` times the norm of `S`, up to constants, and
`Flow.ChainBound.Stmt`. The points of one block have distances at most `2ℓ`. For five corrections
there are at least two bonds between the two blocks, and three if the last correction is not in the
first block: the sums `∑ w(x)²` and `∑ (1+|x|) w(x)³` are at most `Λ`. For six, at least three bonds
join the three blocks, so that they contain a cycle; one keeps two bonds of the cycle for one of
the sums, with the inequality of Cauchy and Schwarz, and the other sum and the factor `1+|w|` give
`K` each. -/
def Flow.BlocksMixed.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ → IsRange L g σ K ℓ A →
    IsFreeBond σ K ℓ R → IsDriftLaw μ Q → IsCorrection ℓ A D →
    (∀ c : Fin 5 → Fin 2, IsFiveBlocks c → ¬IsConsecutive c →
      |diffusivityBlocks μ K (lawBond μ K R D) D c| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 5) ∧
    ∀ c : Fin 6 → Fin 3, IsSixBlocks c → ¬IsConsecutive c →
      |diffusivityBlocks μ K (lawBond μ K R D) D c| ≤
        logs C g * (g ^ (49 / 100 : ℝ)) ^ 6 * K ^ 2

/-- §7.6: the consecutive divisions `AABBB`, `AAABB` and `AABBCC`, `Λ ε⁵` and `Λ ε⁶`, without
a power of `K`, although the sums of the absolute values have one.

Proof: as for the pairing `AABB` in `Flow.FourSecond.Stmt`. The sum over the positions inside a
block gives an operator `𝖬`, for a pair or a triple, with norm at most `Λ ε²` or `Λ ε³`, which
vanishes on constants and commutes with the symmetries (`Flow.FourShort.Stmt`). In physical space:
the last block gives the odd sources `V_i = 𝖬 x̂_i` and one more source; the sums of the bonds over
the positions, `∑_t 𝖱̄(-t) U` and `∑_t t_i 𝖱̄(-t) V_i`, are bounded up to constants
(`Flow.MeanSum.Stmt`), and the next operator `𝖬` vanishes on constants. -/
def Flow.BlocksShort.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ → IsRange L g σ K ℓ A →
    IsFreeBond σ K ℓ R → IsDriftLaw μ Q → IsCorrection ℓ A D →
    (∀ c : Fin 5 → Fin 2, IsFiveBlocks c → IsConsecutive c →
      |diffusivityBlocks μ K (lawBond μ K R D) D c| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 5) ∧
    ∀ c : Fin 6 → Fin 3, IsSixBlocks c → IsConsecutive c →
      |diffusivityBlocks μ K (lawBond μ K R D) D c| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 6

/-- §7.6: the terms with at least five and less than 40 corrections are at most
`Λ ε⁵ K`.

Proof: five and six corrections from the four statements above, with `ε K ≤ 1`. For `n ≥ 7`
corrections `Flow.ClusterSum.Stmt` gives `Λ εⁿ K^{⌊n/2⌋}`, and this is at most `Λ ε⁵ K`, since
`n - 5 ≥ ⌊n/2⌋ - 1`. -/
def Flow.HighOrders.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ → IsRange L g σ K ℓ A →
    IsFreeBond σ K ℓ R → IsDriftLaw μ Q → IsCorrection ℓ A D → ∀ m : ℕ, 4 ≤ m → m < 39 →
      |diffusivityTerm μ K (lawBond μ K R D) D m| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 5 * K

end PlanarDrift
