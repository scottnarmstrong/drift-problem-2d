module

public import PlanarDrift.Defs.FlowChain

/-! Subsection 7.3, the mean resolvent `𝖱̄ = (1 - γ𝖧 - γ𝖣̄)⁻¹` as a bond (`u.s7.free`,
`x.s7.meanres`, Lemma 7.5, Lemma 7.6, `u.s7.xhat`, (7.20); §7.3, §7.5,
§7.6).

**Route** (difference V1, `docs/mean-resolvent.md`): no Fourier variables. `𝖱̄` is the
Neumann series `meanBond` around the free bond, and the cancellation in the third bound of
Lemma 7.6 (i) comes from parity, `T(h ∘ (-1)) = (Th) ∘ (-1)`. Of Lemma 7.5 only `p = 0` is
needed, `Flow.MeanSum.Stmt`.

**Weights.** `x` is the difference of the points. The weight is `e^{-κ|x|/(K+ℓ)}`, with `K+ℓ` and
not `K`: the datum lives in a square of side `ℓ`, so for `K < ℓ` a source at a distance `|x| < ℓ/2`
is seen without any decay. A sum over `x` with this weight gives `(K+ℓ)^j ≤ Λ K^j`.

**Differences.** The derivative `K∂_K` of the paper is replaced by the difference of the values at
`K` and at `K' ∈ [K, 2K]` (difference V2). A mean correction `T` does not depend on `K`.

**Constants.** `L` bounds the powers of logarithms in the data (`IsRange`), then come `C` and `g₀`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- `u.s7.free`: the free bond `(1-γ𝖧)⁻¹ = 1 + γG` exists, and it satisfies the bounds of Lemma 7.6
(i), here with constants which are powers of `ℓ` and with one logarithm. The third clause is the
bound for the difference. The last one is the expansion (7.20), §7.6, for the free bond:
at a distance, `(1+γG)u` is a linear function up to constants and an error of the second order.

Proof: `Bg.YukawaDeriv.Stmt`, `Bg.YukawaMass.Stmt`, `Bg.YukawaBasic.Stmt` for the kernel of `G`,
which is `σ⁻¹ yukawa (θ/σ)`, with `√(θ/σ) ≥ 1/(√2 K)`; `LocalSpace.negNorm_le_avgNorm`: the norm is
at most that of `H¹`; for `|x| ≤ 2ℓ` Young's inequality, and `Flow.SpaceMaps.Stmt` (i) for the term
`u`. -/
def Flow.FreeBond.Stmt : Prop :=
  ∃ C : ℕ, ∀ (σ K : ℝ) (ℓ : ℕ), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → 3 ≤ ℓ →
    (∃ R, IsFreeBond σ K ℓ R) ∧ ∀ R, IsFreeBond σ K ℓ R →
      IsBond (C * (ℓ : ℝ) ^ C * (1 + Real.log K)) (1 / 4) (K + ℓ) R ∧
      (∀ x u, 4 * (ℓ : ℝ) < ‖latticePoint x‖ →
        (R x u - ((1 - (K ^ 2)⁻¹) * u.integral) • ∑ j,
            freeSlope σ K j (latticePoint x) • LocalSpace.coord ℓ j).osc ≤
          C * (ℓ : ℝ) ^ C * Bg.weight 2 (1 / 4) (K + ℓ) x * ‖u‖) ∧
      ∀ (K' : ℝ) (R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ), K ≤ K' → K' ≤ 2 * K →
        IsFreeBond σ K' ℓ R' → ∀ x u,
        (R' x u - R x u).osc ≤ C * (ℓ : ℝ) ^ C * (1 + Real.log K) * (K ^ 2)⁻¹ *
          ((1 + ‖latticePoint x‖) * Bg.weight 0 (1 / 4) (K' + ℓ) x) * ‖u‖ ∧
        (4 * (ℓ : ℝ) < ‖latticePoint x‖ →
          (R' x u - R x u - u.integral • ∑ j,
              ((1 - (K' ^ 2)⁻¹) * freeSlope σ K' j (latticePoint x) -
                (1 - (K ^ 2)⁻¹) * freeSlope σ K j (latticePoint x)) •
                LocalSpace.coord ℓ j).osc ≤
            C * (ℓ : ℝ) ^ C * (1 + Real.log K) * (K ^ 2)⁻¹ *
              Bg.weight 0 (1 / 4) (K' + ℓ) x * ‖u‖)

/-- A source is odd. The coordinates and `T x_i`, for a mean correction `T`, are odd. -/
def SourceSpace.IsOdd (u : SourceSpace) : Prop := ∀ᵐ x, u.fn (-x) = -u.fn x

/-- Lemma 7.5 and Lemma 7.6 (iii), (iv) for `𝖣̄ = 0`, §7.3, §7.3. (i) The sum over
all positions of a source: it is `θ⁻¹ ∫u` up to a term which is bounded, uniformly in `K`, and
which changes by `K⁻²` between `K` and `K'`. "By summing (i) we would lose at least a factor `K`."
(ii) The same for an odd source with the factor `x_i`, up to constants. (iii) The functionals
`θ∫𝖱°u` and `θ∫y_i 𝖱°u` are `∫u` and `∫y_i u`. The series converge absolutely by
`Flow.FreeBond.Stmt`.

Proof: `Flow.Torus.Stmt`, for (i) with `u`; for (ii) with `x_i u` and `∂_i(G*u)`, since
`(θ-σΔ)(x_i G*u) = x_i u - 2σ∂_i(G*u)`. The passage from a period to `U_0` costs a power of `ℓ`. -/
def Flow.FreeSum.Stmt : Prop :=
  ∃ C : ℕ, ∀ (σ K K' : ℝ) (ℓ : ℕ) (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ),
    σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → K' ≤ 2 * K → 3 ≤ ℓ → IsFreeBond σ K ℓ R →
    IsFreeBond σ K' ℓ R' → ∀ u : SourceSpace,
      (Summable (fun x => R x u) ∧
        ‖∑' x, R x u - (K ^ 2 * u.integral) • LocalSpace.one ℓ‖ ≤ C * (ℓ : ℝ) ^ C * ‖u‖ ∧
        ‖(∑' x, R' x u - (K' ^ 2 * u.integral) • LocalSpace.one ℓ) -
            (∑' x, R x u - (K ^ 2 * u.integral) • LocalSpace.one ℓ)‖ ≤
          C * (ℓ : ℝ) ^ C * (K ^ 2)⁻¹ * ‖u‖) ∧
      (u.IsOdd → ∀ i : Fin 2, Summable (fun x : Fin 2 → ℤ => (x i : ℝ) • R x u) ∧
        (∑' x : Fin 2 → ℤ, (x i : ℝ) • R x u).osc ≤ C * (ℓ : ℝ) ^ C * ‖u‖ ∧
        (∑' x : Fin 2 → ℤ, (x i : ℝ) • R' x u - ∑' x : Fin 2 → ℤ, (x i : ℝ) • R x u).osc ≤
          C * (ℓ : ℝ) ^ C * (K ^ 2)⁻¹ * ‖u‖) ∧
      meanFunctional K R u = u.integral ∧ ∀ i, momentFunctional K R i u = u.moment i

/-- `x.s7.meanres`, Lemma 7.6 (i) (first two bounds) and Lemma 7.6 (ii) (second bound), §7.3
and §7.3: the series of `𝖱̄` converges in the operator norm, `𝖱̄` solves both forms of the
resolvent equation `(1 - γ𝖧 - γ𝖣̄)𝖱̄ = 1`, multiplied by the free bond, and it is a bond with the
exponent `κ = 1/10`. The difference of `𝖱̄` and the free bond has the additional factor `εK`; the
paper has `ε`, by Fourier variables. The factor `εK ≤ g^{1/8}/Λ` suffices for all uses.

Proof: `docs/mean-resolvent.md`, table, first row: `‖T h‖ ≤ A |h|`, `Bg.LatticeConv.Stmt`
with `c = 1/4` and `κ = 1/10`, and `Λ ε K ≤ 1/2`. -/
def Flow.MeanBond.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (T : LocalSpace ℓ →L[ℝ] SourceSpace),
    g ≤ g₀ → IsRange L g σ K ℓ A → IsFreeBond σ K ℓ R → IsMeanCorrection ℓ A T →
    (∀ m x, Summable fun y => ((R (x - y)).comp T).comp (bornBond (1 - (K ^ 2)⁻¹) R T m y)) ∧
    (∀ x, Summable fun m => bornBond (1 - (K ^ 2)⁻¹) R T m x) ∧
    (∀ x, HasSum (fun y => (1 - (K ^ 2)⁻¹) •
        ((R (x - y)).comp T).comp (meanBond (1 - (K ^ 2)⁻¹) R T y))
      (meanBond (1 - (K ^ 2)⁻¹) R T x - R x)) ∧
    (∀ x, HasSum (fun y => (1 - (K ^ 2)⁻¹) •
        ((meanBond (1 - (K ^ 2)⁻¹) R T (x - y)).comp T).comp (R y))
      (meanBond (1 - (K ^ 2)⁻¹) R T x - R x)) ∧
    IsBond (logs C g) (1 / 10) (K + ℓ) (meanBond (1 - (K ^ 2)⁻¹) R T) ∧
    IsBond (logs C g * (g ^ (49 / 100 : ℝ) * K)) (1 / 10) (K + ℓ)
      (fun x => meanBond (1 - (K ^ 2)⁻¹) R T x - R x)

/-- Lemma 7.6 and Lemma 7.6 (ii) (third bound), §7.3, for differences: for `K ≤ K' ≤
2K` the bonds at `K'` and at `K` differ, up to constants, by `Λ K⁻² (1+|x|) e^{-κ|x|/(K'+ℓ)}`, and
the difference of the same expression with the free bonds has the additional factor `εK`.

Proof: `docs/mean-resolvent.md`, table, rows 2–5. A source is the sum of an even and an odd
one. For an even source and `|x| ≤ K` one needs the cancellation of `y` and `-y` in the
convolution, with the second derivatives of `G` from the last clauses of `Flow.FreeBond.Stmt`. -/
def Flow.MeanDot.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (T : LocalSpace ℓ →L[ℝ] SourceSpace),
    g ≤ g₀ → IsTwoLengths L g σ K K' ℓ A R R' → IsMeanCorrection ℓ A T → ∀ x u,
      (meanBond (1 - (K' ^ 2)⁻¹) R' T x u - meanBond (1 - (K ^ 2)⁻¹) R T x u).osc ≤
        logs C g * (K ^ 2)⁻¹ * ((1 + ‖latticePoint x‖) * Bg.weight 0 (1 / 10) (K' + ℓ) x) * ‖u‖ ∧
      ((meanBond (1 - (K' ^ 2)⁻¹) R' T x u - R' x u) -
          (meanBond (1 - (K ^ 2)⁻¹) R T x u - R x u)).osc ≤
        logs C g * (g ^ (49 / 100 : ℝ) * K) * (K ^ 2)⁻¹ *
          ((1 + ‖latticePoint x‖) * Bg.weight 0 (1 / 10) (K' + ℓ) x) * ‖u‖

/-- Lemma 7.5 at `p = 0`, Lemma 7.6 (iii), Lemma 7.6 (iv) and `u.s7.xhat`, §7.3,
§7.5: the sums over all positions, with bounds which do not contain a factor `K`. Here `R̄`
is the mean bond at `K`, `R̄'` that at `K'`, and `Ψ`, `Ψ_i` are `meanFunctional`,
`momentFunctional`.

(i) `∑_x R̄ x u` is `θ⁻¹Ψ(u)` up to a bounded datum; so a functional which vanishes on constants
gains a factor `K`. (ii) `Ψ(u)` is `∫u` up to `Λε‖u‖`, and `Ψ_i(u)` is `∫x_i u` up to `Λε‖u‖`; and
`Ψ(u) = 0` if `u` is odd. (iii) For an odd source `∑_x x_i R̄ x u` is bounded up to constants. (iv)
`x̂_i` and the corresponding function for `|x|²` differ from `x_i` and `|x|²` by `Λε`, up to
constants for the second one. All differences between `K` and `K'` have the additional factor
`K⁻²`.

Proof: sum the equation of `Flow.MeanBond.Stmt` over `x`, with `Flow.FreeSum.Stmt`. As `T` vanishes
on constants, `∑R̄` satisfies a linear equation with a contraction of norm `Λε`, without a factor
`K`. For (iii) use `x_i = (x-y)_i + y_i` and parity: `T` maps even data to even sources and odd
ones to odd ones. For (iv): `T x_i` is odd, and `T(|x|²)` is a source. -/
def Flow.MeanSum.Stmt : Prop :=
  ∀ L : ℕ, ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (T : LocalSpace ℓ →L[ℝ] SourceSpace)
    (Rm Rm' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ), g ≤ g₀ →
    IsTwoLengths L g σ K K' ℓ A R R' → IsMeanCorrection ℓ A T → Rm = meanBond (1 - (K ^ 2)⁻¹) R T →
    Rm' = meanBond (1 - (K' ^ 2)⁻¹) R' T →
    (∀ u : SourceSpace, Summable (fun x => Rm x u) ∧
      ‖∑' x, Rm x u - (K ^ 2 * meanFunctional K Rm u) • LocalSpace.one ℓ‖ ≤ logs C g * ‖u‖ ∧
      ‖(∑' x, Rm' x u - (K' ^ 2 * meanFunctional K' Rm' u) • LocalSpace.one ℓ) -
          (∑' x, Rm x u - (K ^ 2 * meanFunctional K Rm u) • LocalSpace.one ℓ)‖ ≤
        logs C g * (K ^ 2)⁻¹ * ‖u‖) ∧
    (∀ u : SourceSpace, (u.IsOdd → meanFunctional K Rm u = 0) ∧
      |meanFunctional K Rm u - u.integral| ≤ logs C g * g ^ (49 / 100 : ℝ) * ‖u‖ ∧
      |meanFunctional K' Rm' u - meanFunctional K Rm u| ≤
        logs C g * g ^ (49 / 100 : ℝ) * (K ^ 2)⁻¹ * ‖u‖ ∧
      ∀ i, |momentFunctional K Rm i u - u.moment i| ≤ logs C g * g ^ (49 / 100 : ℝ) * ‖u‖ ∧
        |momentFunctional K' Rm' i u - momentFunctional K Rm i u| ≤
          logs C g * g ^ (49 / 100 : ℝ) * (K ^ 2)⁻¹ * ‖u‖) ∧
    (∀ (u : SourceSpace) (i : Fin 2), u.IsOdd →
      Summable (fun x : Fin 2 → ℤ => (x i : ℝ) • Rm x u) ∧
      (∑' x : Fin 2 → ℤ, (x i : ℝ) • Rm x u).osc ≤ logs C g * ‖u‖ ∧
      (∑' x : Fin 2 → ℤ, (x i : ℝ) • Rm' x u - ∑' x : Fin 2 → ℤ, (x i : ℝ) • Rm x u).osc ≤
        logs C g * (K ^ 2)⁻¹ * ‖u‖) ∧
    ∀ i, ‖linearHat K Rm T i - LocalSpace.coord ℓ i‖ ≤ logs C g * g ^ (49 / 100 : ℝ) ∧
      ‖linearHat K' Rm' T i - linearHat K Rm T i‖ ≤
        logs C g * g ^ (49 / 100 : ℝ) * (K ^ 2)⁻¹ ∧
      (squareHat K Rm T - LocalSpace.sq ℓ).osc ≤ logs C g * g ^ (49 / 100 : ℝ) ∧
      (squareHat K' Rm' T - squareHat K Rm T).osc ≤ logs C g * g ^ (49 / 100 : ℝ) * (K ^ 2)⁻¹

end PlanarDrift
