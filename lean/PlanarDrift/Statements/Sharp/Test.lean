module

public import PlanarDrift.Defs.Excess
public import PlanarDrift.Statements.Sharp.Main

/-! Section 13, Lemma 13.1 (§13.1), first part: the numbers of §§13–13.1 for large lengths, the
tiles, the event that all tiles near the origin are good (§13.1), and the gauge at the length
`r₀` in units of `r` in the square `□` which consists of tiles.

**Plan.** All limits are for fixed `η`, so every constant may depend on `η`. The estimates of Step
1 (`TestSplit.lean`) and of the tiles (`TestFlux.lean`) are deterministic, for any gauge in a
square, in units of `r`. Probability enters in `Sharp.Test.GoodTiles`, in the sum of the local
flux defects and in Step 3 (`TestLeading.lean`).  has the table of the
leaves.

**Units.** In units of `r` the square is `□ = openSquare 0 ((2m+1) h)`, the tiles are
`openSquare (h z) h` for `|z|_∞ ≤ m`, and the direction is `p = unitX = (1,0)`. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- The vector `p = (1,0)` of §13.1. -/
noncomputable abbrev unitX : Plane := EuclideanSpace.single 0 1

/-! ### Large lengths -/

/-- What Section 13 uses about the numbers of §11.4 for large `r` and fixed `η`, §§13–13.1:
powers of `log g⁻¹` are at most `g^{-ε}`, where `ε` is any number fixed in advance. -/
structure Sharp.IsLarge (S : Scales) (ε : ℝ) : Prop where
  g_pos : 0 < S.g
  g_le : S.g ≤ ε
  one_le_r : 1 ≤ S.r
  le_r₀ : ε⁻¹ ≤ S.r₀
  one_le_r₀ : 1 ≤ S.r₀
  le_h : S.g ^ (1 / 10 : ℝ) / 2 ≤ S.h
  h_le : S.h ≤ S.g ^ (1 / 10 : ℝ)
  odd_N : Odd S.N
  le_N : 24 ≤ S.N
  N_le : (S.N : ℝ) + 1 ≤ S.g ^ (-ε)
  /-- `g^{1/2} ≤ D_r ≤ δ`. -/
  sqrt_le : √S.g ≤ S.D
  D_le : S.D ≤ S.δ
  δ_le : S.δ ≤ S.g ^ (1 / 2 - ε)
  /-- The coupling at the length `r₀`. -/
  le_coupling : S.g ≤ coupling S.η S.Q S.r₀
  coupling_le : coupling S.η S.Q S.r₀ ≤ 2 * S.g
  /-- `σ = ā_{r₀}`. -/
  σ_mem : S.σ ∈ Icc (1 / 2 : ℝ) 2

/-- §§13–13.1: these numbers for large powers of two. The threshold depends on everything.

Inputs: `Sharp.Numbers` of `Statements/Sharp/Iterated.lean`, taken as a hypothesis, which contains
`Residual.IsRegular` (with the length `r₀` in its last clause, for the coupling); new are only
`g^{1/2} ≤ D_r ≤ δ`, for `A, C_*, P ≥ 1` and `log g⁻¹ ≥ 1`, and that `r₀`, `r ≥ 1`. -/
def Sharp.Test.Numbers.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ A : ℝ, 100 ≤ A →
    AtAllLengths μ Q A fun S => ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Sharp.IsLarge (S (2 ^ n)) ε

/-! ### Tiles -/

/-- The indices `z ∈ ℤ²` with `|z|_∞ ≤ m`. -/
def tileBox (m : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m

/-- The number `m` for which the square `□` of §13.1, with side `(2m+1) h`, contains the square of
side `2 L₀`. -/
noncomputable def Scales.halfTiles (S : Scales) (L₀ : ℝ) : ℕ := ⌈L₀ / S.h⌉₊

/-- The tiles partition `□`, §13.1: they are disjoint, contained in `□`, of area `h²`, and cover
it up to a null set; integrals over `□` are sums. From `Bg.Cells` for the `(2m+1)²` squares, whose
centres are the points `h z`. -/
def Bg.OddTiles.Stmt : Prop :=
  ∀ (m : ℕ) (h : ℝ), 0 < h →
    (∀ z ∈ tileBox m, openSquare (h • latticePoint z) h ⊆ openSquare 0 ((2 * m + 1) * h) ∧
      volume.real (openSquare (h • latticePoint z) h) = h ^ 2) ∧
    (∀ z z' : Fin 2 → ℤ, z ≠ z' →
      Disjoint (openSquare (h • latticePoint z) h) (openSquare (h • latticePoint z') h)) ∧
    volume (openSquare 0 ((2 * m + 1) * h) \
      ⋃ z ∈ tileBox m, openSquare (h • latticePoint z) h) = 0 ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Plane → E),
      IntegrableOn f (openSquare 0 ((2 * m + 1) * h)) →
      ∫ x in openSquare 0 ((2 * m + 1) * h), f x =
        ∑ z ∈ tileBox m, h ^ 2 • ⨍ x in openSquare (h • latticePoint z) h, f x

/-- The gauge `(ρ, k, 𝐞)` at the length `h`, in units of `r`, for the drift `β`, in the square `□`
which consists of the tiles `|z|_∞ ≤ m`: what §13.1 says on the good event. The number `C₁`
depends only on the side of `□`. -/
structure IsTiledGauge (C₁ δ σ h : ℝ) (m : ℕ) (β : Plane → Plane) (ρ k : Plane → ℝ)
    (e : Plane → Plane) : Prop where
  h_mem : h ∈ Ioc (0 : ℝ) 1
  δ_mem : δ ∈ Ioc (0 : ℝ) 1
  σ_mem : σ ∈ Icc (1 / 2 : ℝ) 2
  gauge : IsLocalGauge (openSquare 0 ((2 * m + 1) * h)) h β ρ k e
  /-- The residual is of class `C¹` on the plane. -/
  contDiff : ContDiff ℝ 1 e
  /-- `|𝐞| ≤ δ h⁻¹` in `□`, §13.1, up to the boundary. -/
  small : ∀ y ∈ closure (openSquare 0 ((2 * m + 1) * h)), h * ‖e y‖ ≤ δ
  /-- `‖𝐞‖_{C^{1/8}(□)} ≤ C δ h⁻²`, §13.1. -/
  holder : holderNorm (1 / 8) 0 ((2 * m + 1) * h) e ≤ ENNReal.ofReal (C₁ * δ / h ^ 2)
  /-- The excess of the tiles, §13.1. -/
  tile : ∀ z ∈ tileBox m, excess (h • latticePoint z) h ρ k σ ≤ ENNReal.ofReal δ
  /-- The excess of `□`, §13.1. For subsquares use `TK.SquaresCover` with one square. -/
  excess_le : excess 0 ((2 * m + 1) * h) ρ k σ ≤ ENNReal.ofReal (C₁ * δ)

/-- §13.1, deterministic: if `𝒢(□_z)` holds for the tiles in `□`, then the gauge at the length
`r₀`, in units of `r`, is as in `IsTiledGauge`, for the drift `ηr b(r ·)`.

Inputs: `Excess.LocalGauge` and `Gauge.Divergence` (class `C¹`), the change of units
(`Gauge.Affine`, or the chain rule: `h² r² = r₀²`), `CG.Affine`; the clause `residual` of `𝒢(□_z)`
in the halo, which contains the closure of the tile and its neighbours, since `N ≥ 3`: two points
at a distance less than `h` lie in one halo, for two others use the supremum; the central one of
the `N²` squares for the excess; `TK.SquaresCover` for `□`. Closest proof:
`Proofs/Excess/TilesA/Halo.lean`. -/
def Sharp.Test.GoodGauge.Stmt : Prop :=
  ∀ L₀ : ℝ, 0 < L₀ → ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (S : Scales) (m : ℕ) (b : Drift), 0 < S.η → 0 < S.r →
    0 < S.r₀ → S.h ≤ 1 → Odd S.N → 3 ≤ S.N → S.δ ∈ Ioc (0 : ℝ) 1 → S.σ ∈ Icc (1 / 2 : ℝ) 2 →
    (2 * m + 1) * S.h ∈ Icc L₀ (3 * L₀) → (∀ z ∈ tileBox m, b ∈ S.good z) →
    IsTiledGauge C₁ S.δ S.σ S.h m (fun x => (S.η * S.r) • b (S.r • x))
      (rescale 0 S.r (density S.η b S.r₀)) (rescale 0 S.r (stream S.η b S.r₀))
      (rescale 0 S.r (S.r • residual S.η b S.r₀))

/-- §13.1: almost surely, for all large powers of two, the squares `□_z` in a fixed multiple of
the unit square, in units of `r`, are good and locally good.

Inputs: `Residual.GoodProb` at the length `s = r₀ = R` (`A` is at least `2^{1/2}` times its
constant), at most `C h⁻²` squares, `9P/10 > 1.2`; `Sharp.PowerSum`, `Sharp.Test.Numbers`, and
the lemma of Borel and Cantelli (`measure_limsup_atTop_eq_zero`). For the numbers `L₀ ∈ ℕ` there
is one null set, but `L₀` is fixed here. -/
def Sharp.Test.GoodTiles.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → AtAllLengths μ Q A fun S => ∀ L₀ : ℝ, 0 < L₀ →
      ∀ᵐ b ∂μ, ∀ᶠ n : ℕ in atTop, ∀ z ∈ tileBox ((S (2 ^ n)).halfTiles L₀),
        b ∈ (S (2 ^ n)).good z ∧
          IsLocallyGood μ Q (S (2 ^ n)).η (S (2 ^ n)).P (S (2 ^ n)).N (S (2 ^ n)).δ (S (2 ^ n)).r₀
            ((S (2 ^ n)).r₀ • latticePoint z) b

/-- (6.1) for `u`, §13.1, in units of `r`: the solutions of `-Δu + β·∇u = 0` with `β = η' b'`
solve `-∇·(𝐚∇u) + 𝐞·∇u = 0`. From `Good.GaugePrimal` with `f = 0`; the two integrals in
`IsHomogeneousSol` converge, because `b'` is bounded. -/
def Sharp.Test.GaugedEquation.Stmt : Prop :=
  ∀ (V : Set Plane) (η' h : ℝ) (b' e : Plane → Plane) (ρ k : Plane → ℝ), IsOpen V → 0 < h →
    Measurable b' → (∀ x, ‖b' x‖ ≤ 1) → IsLocalGauge V h (fun x => η' • b' x) ρ k e →
    ∀ (u : Plane → ℝ) (p : Plane → Plane), IsHomogeneousSol V (fun x => η' • b' x) u p →
      IsWeakSol V ρ k 0 (fun x => -⟪e x, p x⟫) p

end PlanarDrift
