module

public import PlanarDrift.Defs.Coarse

/-! Good squares, Definition 3.5, §3.5, for a general gauge `(ρ, k)` with a residual `e`. -/

@[expose] public section

open Set
open scoped ENNReal

namespace PlanarDrift

/-- The square with centre `x` and side `S` is `δ`-good at the length `r` (Definition 3.5, §3.5),
for
the fields `ρ = ρ_r`, `k = k_r`, `e = 𝐞_r` and the diffusivity `σ = ā_r`.

The definition in the paper supposes `r ≥ 1`, `ā_r ∈ [1/2, 2]`, `δ ∈ (0, 1]` and `S ≥ r`. These are
hypotheses of the statements, and not a part of this predicate: in units of `S` (§7.1, §8.1) the
length `r` is less than one. The predicate does not depend on the unit of length. -/
structure IsGood (ρ k : Plane → ℝ) (e : Plane → Plane) (σ r δ : ℝ) (x : Plane) (S : ℝ) : Prop where
  /-- `S ‖𝐞_r‖_{C^{1/8}(□)} ≤ δ`. -/
  residual : ENNReal.ofReal S * holderNorm (1 / 8) x S e ≤ ENNReal.ofReal δ
  /-- `ℰ_r(□') ≤ δ` for each of the squares `□' = x + r z + (-r/2, r/2)²`, `z ∈ ℤ²`, which
  intersect `□`. -/
  excess : ∀ z : Fin 2 → ℤ,
    (openSquare (x + r • latticePoint z) r ∩ openSquare x S).Nonempty →
      excess (x + r • latticePoint z) r ρ k σ ≤ ENNReal.ofReal δ

end PlanarDrift
