module

public import PlanarDrift.Defs.FlowThree

/-! Subsection 7.6, Steps 3 to 5 of the proof of Proposition 7.11, §7.6: the difference
between two lengths for four corrections. The pairing `ABAB` gives the main term of the
proposition, all others give errors. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- The pairing `ABAB` of four corrections. -/
def pairABAB : Fin 4 → Bool := ![false, true, false, true]

/-- The pairing `ABBA` of four corrections. -/
def pairABBA : Fin 4 → Bool := ![false, true, true, false]

/-- The pairing `AABB` of four corrections. -/
def pairAABB : Fin 4 → Bool := ![false, false, true, true]

/-- The function `V = |∇G|² x·∇G / 2` of §7.6, where `G` is the kernel of `(θ-σΔ)⁻¹`. -/
noncomputable def cubicSlope (σ K : ℝ) (x : Plane) : ℝ :=
  1 / 2 * (∑ j, freeSlope σ K j x ^ 2) * ∑ j, x j * freeSlope σ K j x

/-- §7.6, integrated in `log K`: the sum over the lattice points with `|x| > 10ℓ` of the
difference of `V` between `K'` and `K` is `-(8π²σ³)⁻¹ log (K'/K)`, up to `C ℓ^C K⁻¹`.

Proof: `V(x) = |x|⁻² v(|x|/K)`, with a function `v` which tends to `-(2πσ)⁻³/2` at zero. In polar
coordinates the integral over the plane of the difference is `2π v(0) log (K'/K)`, the integral of
Frullani. The part `|x| ≤ 10ℓ` of the integral and the difference of the sum and the integral:
`Bg.YukawaDeriv.Stmt` and `Bg.YukawaMass.Stmt`, as for `Flow.LatticeGreen.Stmt`. -/
def Flow.LatticeCube.Stmt : Prop :=
  ∃ C : ℕ, ∀ (σ K K' : ℝ) (ℓ : ℕ), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → K' ≤ 2 * K → 1 ≤ ℓ →
    Summable ({x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
      fun x => cubicSlope σ K (latticePoint x)) ∧
    |∑' x, {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
        (fun x => cubicSlope σ K' (latticePoint x) - cubicSlope σ K (latticePoint x)) x +
      (8 * Real.pi ^ 2 * σ ^ 3)⁻¹ * Real.log (K' / K)| ≤ C * (ℓ : ℝ) ^ C * K⁻¹

/-- §7.6, `m = 4`: the difference of the term with four corrections between `K'` and `K` is that of
the sum over the three pairings, up to `Λ ε⁴ K⁻²`.

Proof: as for `Flow.FourDifference.Stmt`, with the operator-valued form of `Flow.FourChain.Stmt`
for bonds which depend on the position in the chain: only configurations with one cluster
contribute to the difference, and one of the bonds, the functionals or the functions `linearHat`,
`squareHat` is a difference between `K'` and `K`. -/
def Flow.FourSplit.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
    IsTwoLengths L g σ K K' ℓ A R R' → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |(diffusivityTerm μ K' (lawBond μ K' R' D) D 3 - diffusivityTerm μ K (lawBond μ K R D) D 3) -
        ((diffusivityPairing μ K' (lawBond μ K' R' D) D pairABAB -
            diffusivityPairing μ K (lawBond μ K R D) D pairABAB) +
          (diffusivityPairing μ K' (lawBond μ K' R' D) D pairABBA -
            diffusivityPairing μ K (lawBond μ K R D) D pairABBA) +
          (diffusivityPairing μ K' (lawBond μ K' R' D) D pairAABB -
            diffusivityPairing μ K (lawBond μ K R D) D pairAABB))| ≤
      logs C g * (g ^ (49 / 100 : ℝ)) ^ 4 * (K ^ 2)⁻¹

/-- §7.6, `AABB`: the difference between `K'` and `K` is at most `Λ ε⁴ K⁻²`.

Proof: as in `Flow.FourSecond.Stmt`; the operators `𝖬` (`Flow.FourShort.Stmt`) and the sums of the
bond over the positions (`Flow.MeanSum.Stmt`) have differences with the factor `K⁻²`. -/
def Flow.FourBlocks.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
    IsTwoLengths L g σ K K' ℓ A R R' → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |diffusivityPairing μ K' (lawBond μ K' R' D) D pairAABB -
        diffusivityPairing μ K (lawBond μ K R D) D pairAABB| ≤
      logs C g * (g ^ (49 / 100 : ℝ)) ^ 4 * (K ^ 2)⁻¹

/-- §7.6, `ABBA`: the difference between `K'` and `K` is at most `Λ (ε⁴ K⁻¹ + ε⁵ K)`. (The
paper has `ε⁵` in place of `ε⁵ K`; the factor is that of `Flow.LongBond.Stmt`.)

Proof: let `x` be the distance of the pairs `A` and `B`. For `|x| ≤ 10ℓ` all bonds are short, and
`Flow.MeanDot.Stmt` gives `Λ ε⁴ K⁻²`. For the others insert `Flow.LongBond.Stmt` for the two bonds
between `A` and `B`. After this the pair `B` enters only through the integrals of the sources `𝖬
x_j`, and these are zero, since `𝖬 x_j` is odd. The errors are at most `Λ ε⁴ ∑_x K⁻² (εK +
1/(1+|x|)) e^{-κ|x|/(K+ℓ)}`. -/
def Flow.FourReturn.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
    IsTwoLengths L g σ K K' ℓ A R R' → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |diffusivityPairing μ K' (lawBond μ K' R' D) D pairABBA -
        diffusivityPairing μ K (lawBond μ K R D) D pairABBA| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 4 * K⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 5 * K)

/-- §7.6, `ABAB`, the main term: the difference between `K'` and `K` is
`-Z₀² (2π²σ³)⁻¹ log (K'/K)`, up to `Λ (ε⁴ K⁻¹ + ε⁵ K)`. (The contribution to `ã` is a quarter of
this. The paper has `ε⁵` in place of `ε⁵ K`, see `Flow.FourReturn.Stmt`.)

Proof: insert `Flow.LongBond.Stmt` for the three bonds, and replace the functionals and the
functions `linearHat`, `squareHat` by those for `T = 0`. In `secondMoment` only the term
`2 w·x` with the position `w` of the last correction remains, where `w` may be replaced by the
distance `-x` of the pairs, since otherwise a factor `|x|` is lost. By the symmetries `∑_z
𝔼[∫𝖣'_0 x_i ∫𝖣'_z x_j] = Z₀ δ_ij`, and the main part is `4 Z₀² ∑ V(x)`. The sum:
`Flow.LatticeCube.Stmt`. -/
def Flow.FourAlternating.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
    IsTwoLengths L g σ K K' ℓ A R R' → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |diffusivityPairing μ K' (lawBond μ K' R' D) D pairABAB -
        diffusivityPairing μ K (lawBond μ K R D) D pairABAB +
        leadingStrength μ D ^ 2 / (2 * Real.pi ^ 2 * σ ^ 3) * Real.log (K' / K)| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 4 * K⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 5 * K)

/-- Proposition 7.11, (7.22), §7.6: `|ã - σ| ≤ Λ ε`, and the difference between
`K'` and `K` is at most `Λ (ε² K⁻² + ε⁴)`. (`Flow.Diffusivity.Stmt` is the weaker form with an
error `ε⁵ K²`, which was sufficient for p.flow.)

Proof: `Flow.Moment.Stmt`, `Flow.SecondOrders.Stmt`, `Flow.FourSecond.Stmt`,
`Flow.HighOrders.Stmt`, and `Flow.MeanSum.Stmt` (ii) for the contribution of `T`. The terms with 40
and more corrections are at most `g⁴`, since `Λ ε K ≤ g^{1/8}`. -/
def Flow.DiffusivitySharp.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
    IsTwoLengths L g σ K K' ℓ A R R' → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |modifiedDiffusivity μ σ K R D - σ| ≤ logs C g * g ^ (49 / 100 : ℝ) ∧
    |modifiedDiffusivity μ σ K' R' D - modifiedDiffusivity μ σ K R D| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 4)

/-- Proposition 7.11, (7.23), §7.6, integrated in `log K`: for `K ≥ 4` and
`K ≤ K' ≤ 2K` the combination of three lengths of `ã` changes by
`-(9/16) Z₀² (8π²σ³)⁻¹ log (K'/K)`, up to `Λ (ε² K⁻⁴ + ε³ K⁻² + ε⁴ K⁻¹ + ε⁵ K)`. The number `Z₀` is
that of `Flow.Coupling.Stmt`; it does not depend on `K`.

Proof: `Flow.Moment.Stmt` at the six lengths, `Flow.MeanMoment.Stmt`, `Flow.PairThree.Stmt`,
`Flow.TripleStep.Stmt`, `Flow.FourSplit.Stmt`, `Flow.FourBlocks.Stmt`, `Flow.FourReturn.Stmt`,
`Flow.FourAlternating.Stmt`, `Flow.HighOrders.Stmt`, and the last clause of
`Flow.SecondOrders.Stmt`. The weights `1`, `-1/2`, `1/16` have the sum `9/16`. The factors `γ^{m+1}`
change by at most `C (m+1) K⁻²`; for three corrections write `F_k = (F_k - F_{K/4}) + F_{K/4}` with
the size in `Flow.TripleStep.Stmt`, since `three γ²` changes only by `C K⁻⁴`. -/
def Flow.DiffusivityThree.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R : ℝ → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ →
    IsThreeLengths L g σ K K' ℓ A R → IsDriftLaw μ Q → IsCorrection ℓ A D →
    |three (fun k => modifiedDiffusivity μ σ k (R k) D) K' -
        three (fun k => modifiedDiffusivity μ σ k (R k) D) K +
        9 / 16 * (leadingStrength μ D ^ 2 / (8 * Real.pi ^ 2 * σ ^ 3)) * Real.log (K' / K)| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 4)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 3 * (K ^ 2)⁻¹ +
        (g ^ (49 / 100 : ℝ)) ^ 4 * K⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 5 * K)

end PlanarDrift
