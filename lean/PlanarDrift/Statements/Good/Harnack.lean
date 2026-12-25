module

public import PlanarDrift.Defs.Gauged
public import PlanarDrift.Defs.Induction

/-! Section 8, Subsection "The Harnack inequality" (§8.4): Theorem 8.9, Proposition 4.7 (§4.3) and
Corollary 8.10, with Step 2 of their proof and the chain of
squares.
 A square with centre `x` and side `S` is the image of the unit square under `y ↦ x + S y`; the
paper has `x = 0` and works in units of `S`. Solutions are continuous (`posSols`), so all bounds are
for every point. `𝐞`, `ρ`, `k` of a gauged square are those of `Defs/Gauged.lean`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-! ### The main statements -/

/-- Theorem 8.9, §8.4, proof §8.4. For a domain `D` in the unit square and a compact
set `K ⊆ D` there are `δ₀` and `C` such that in a `δ₀`-good square, in units of its side, every
positive solution `w` of `𝓛* w = 0` in `D` satisfies `sup_K w/ρ_r ≤ C inf_K w/ρ_r`. The constants do
not depend on the amplitude, the law, the lengths, `σ` or the drift.

Proof: `Good.OfGood`, `Good.HarnackGauged`. -/
def Good.Harnack.Stmt : Prop :=
  ∀ D K : Set Plane, IsOpen D → IsPreconnected D → D ⊆ openSquare 0 1 → IsCompact K → K ⊆ D →
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η σ r δ : ℝ) (b : Drift) (x : Plane) (S : ℝ),
      IsGoodSquare η σ r δ b x S → δ ≤ δ₀ →
      ∀ w ∈ posSols η b ((fun y => x + S • y) '' D), ∀ y ∈ K, ∀ y' ∈ K,
        w (x + S • y) / density η b r (x + S • y) ≤
          C * (w (x + S • y') / density η b r (x + S • y'))

/-- Proposition 4.7, §4.3: if a square of side `r` is `δ₀`-good at the length `r`, then `sup w/ρ_r ≤
C inf w/ρ_r` in the concentric square of side `r/4`, for every `w ∈ 𝒫(□)`. `δ₀` and `C` are
universal. The hypotheses on `η`, `r`, `ā_r` are those of Definition d.good.

Proof: `Good.Harnack` for the unit square and the closure of a quarter of it, §8.4. -/
def Good.HarnackSquare.Stmt : Prop :=
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (μ : Measure Drift) (η r : ℝ) (x : Plane) (b : Drift), 0 < η →
    1 ≤ r → runningDiffusivity μ η r ∈ Icc (1 / 2 : ℝ) 2 → IsGoodAt μ η r δ₀ x r b →
    ∀ w ∈ posSols η b (openSquare x r), ∀ y ∈ openSquare x (1 / 4 * r),
      ∀ y' ∈ openSquare x (1 / 4 * r),
        w y / density η b r y ≤ C * (w y' / density η b r y')

/-- Corollary 8.10, §8.4, proof §8.4: in a `δ₀`-good square of side `S` at the length
`r`, for `S' ≥ S`, the quotient `ρ_{S'}/ρ_r` satisfies Harnack's inequality in the square of side
`S/4`, and it is at least `c (S/S')²` there.
 Proof, Step 4: squares `V` of side `tS` with a small universal `t`, `Good.Smaller`; the potential
`z` of `θ` with the mass `θ = S'⁻²` in `½V` satisfies `z ≤ C θ (tS)²` and `z ≥ c θ (tS)²` in `¼V`
(`Good.PotentialMass` for the constant function `(tS)⁻²`); `ζ ≥ z` by `Good.QuotientComparison`; and
`Good.HarnackMass` for `ζ - z`. That `ρ_{S'}` solves `(S'⁻² + 𝓛*) w = S'⁻²` is `x.model.density`. -/
def Good.Densities.Stmt : Prop :=
  ∃ δ₀ c C : ℝ, 0 < δ₀ ∧ 0 < c ∧ 0 < C ∧ ∀ (η σ r δ : ℝ) (b : Drift) (x : Plane) (S S' : ℝ),
    IsGoodSquare η σ r δ b x S → δ ≤ δ₀ → S ≤ S' → ∀ y ∈ openSquare x (1 / 4 * S),
      c * (S / S') ^ 2 ≤ density η b S' y / density η b r y ∧
      ∀ y' ∈ openSquare x (1 / 4 * S),
        density η b S' y / density η b r y ≤ C * (density η b S' y' / density η b r y')

/-! ### Steps of the proof -/

/-- Theorem 8.9 for a gauged square. The propositions of Subsection 8.4 use it in squares which
are smaller than `r`, and at lengths which vary in a compact interval ("uniformly in `t`", §8.5):
they pass to a concentric square with a fixed ratio of the lengths by `Good.Smaller`. Proof,
Step 3: `Good.Chain`, `Good.Smaller`, `Good.HarnackMass` with `θ = 0`. The quotient `w/ρ` is in
`H¹_loc` by `Good.GaugeProduct`, and its equation is `Good.GaugeAdjoint`. -/
def Good.HarnackGauged.Stmt : Prop :=
  ∀ D K : Set Plane, IsOpen D → IsPreconnected D → D ⊆ openSquare 0 1 → IsCompact K → K ⊆ D →
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ)
      (e : Plane → Plane) (σ r δ : ℝ) (z : Plane) (l : ℝ),
      IsGaugedSquare η b ρ k e σ r δ z l → δ ≤ δ₀ →
      ∀ w ∈ posSols η b ((fun y => z + l • y) '' D), ∀ y ∈ K, ∀ y' ∈ K,
        w (z + l • y) / ρ (z + l • y) ≤ C * (w (z + l • y') / ρ (z + l • y'))

/-- `u.s8.harnack.mass`, Step 2 of the proof, §8.4: Harnack's inequality for nonnegative
continuous solutions of (8.7) in `½□`, with a small mass; `θ l²` is the paper's `θ`. The paper
supposes in addition that `ζ` is positive on the boundary of `½□`; with zero boundary values in the
sense of `H¹₀` this is not needed.
 Proof: let `M` be the supremum of `ζ/ζ₀` in `¼□`, nearly attained at `y`, with `ζ₀` from
`Good.UnitSolution`. `Good.LevelSet` for `ζ - ½Mζ₀` gives a function `f`, and `Good.PotentialMass`
its potential `z`. Then `(ζ - cMz)₋ ≤ cMz` vanishes near the support of `f`, and
`Good.QuotientComparison` in the complement of the support gives `ζ ≥ cMz`. -/
def Good.HarnackMass.Stmt : Prop :=
  ∃ δ₀ θ₀ C : ℝ, 0 < δ₀ ∧ 0 < θ₀ ∧ 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ)
    (e : Plane → Plane) (σ r δ : ℝ) (z : Plane) (l : ℝ),
    IsGaugedSquare η b ρ k e σ r δ z l → δ ≤ δ₀ → ∀ θ : ℝ, 0 ≤ θ → θ * l ^ 2 ≤ θ₀ →
    ∀ (ζ : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z (1 / 2 * l)) ζ p →
      ContinuousOn ζ (openSquare z (1 / 2 * l)) → (∀ x ∈ openSquare z (1 / 2 * l), 0 ≤ ζ x) →
      IsQuotientSol (openSquare z (1 / 2 * l)) ρ k e θ 0 0 ζ p →
      ∀ x ∈ openSquare z (1 / 4 * l), ∀ y ∈ openSquare z (1 / 4 * l), ζ x ≤ C * ζ y

/-- A chain of squares, §8.4: two points of a compact subset `K` of a connected open
set `D` are joined by `m` squares of side `t/4` with nonempty consecutive intersections, whose
concentric squares of side `t` lie in `D` with their closures. `t` and `m` depend on `K` and `D`
only. Proof: `K` lies in a connected compact subset of `D`, which is covered by finitely many such
squares. -/
def Good.Chain.Stmt : Prop :=
  ∀ D K : Set Plane, IsOpen D → IsPreconnected D → IsCompact K → K ⊆ D →
    ∃ (t : ℝ) (m : ℕ), 0 < t ∧ t ≤ 1 ∧ ∀ y ∈ K, ∀ y' ∈ K, ∃ a : ℕ → Plane,
      y ∈ openSquare (a 0) (1 / 4 * t) ∧ y' ∈ openSquare (a m) (1 / 4 * t) ∧
      (∀ i ≤ m, closure (openSquare (a i) t) ⊆ D) ∧
      ∀ i < m, (openSquare (a i) (1 / 4 * t) ∩ openSquare (a (i + 1)) (1 / 4 * t)).Nonempty

end PlanarDrift
