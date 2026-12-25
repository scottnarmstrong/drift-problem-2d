module

public import PlanarDrift.Defs.Residual
public import Mathlib.Probability.Moments.Variance

/-! Definitions for the law of the iterated logarithm, Section 13: the sum of the covariances of the
`ξ_z`, §13.2, and the division of `S_r(φ)` into independent parts, §13.2. The number `n =
⌈g^{-1/100}⌉` is `Scales.n`, and `p = (1,0)`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PlanarDrift.Scales

variable (S : Scales)

/-- `∑_z cov[ξ̂_0, ξ̂_z]`, §11.4 and §13.2. The covariances vanish for `|z|_∞ > N`, so the sum over
`ℤ²` is the sum over `|z|_∞ ≤ N`. -/
noncomputable def covSum (ω : Plane → ℝ) (p : Plane) : ℝ :=
  ∑ z ∈ Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(S.N : ℤ)) S.N,
    cov[S.localCell ω p 0, S.localCell ω p z; S.μ]

/-- `ξ_z - 𝔼[ξ_z]` for `p = (1,0)`, (13.1), §13.1. -/
noncomputable def centeredCell (ω : Plane → ℝ) (z : Fin 2 → ℤ) (b : Drift) : ℝ :=
  S.localCell ω (EuclideanSpace.single 0 1) z b -
    ∫ d, S.localCell ω (EuclideanSpace.single 0 1) z d ∂S.μ

/-- The points of the block with the index `k`, that is of `∏ [n k_i, n k_i + n)`, whose distance
from the boundary of the block is larger than `N`, §13.2. It is empty if `n ≤ 2N`. -/
noncomputable def innerBlock (k : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (S.n * k i + S.N) (S.n * k i + S.n - S.N)

/-- The part of `S_r(φ)` which belongs to the inner points of the block `k`, §13.2. -/
noncomputable def blockPart (ω φ : Plane → ℝ) (k : Fin 2 → ℤ) (b : Drift) : ℝ :=
  S.h * ∑ z ∈ S.innerBlock k, φ (S.h • latticePoint z) * S.centeredCell ω z b

/-- A finite set of blocks which contains every `z` with `|h z| < ρ`. -/
noncomputable def blocks (ρ : ℝ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(⌈ρ / (S.h * S.n)⌉₊ + 1 : ℤ)) (⌈ρ / (S.h * S.n)⌉₊ + 1)

/-- `S_r'`, §13.2: the sum `S_r(φ)` without the points near the boundaries of the blocks. It is read
for `φ` with support in the disk `B_ρ`, and does not depend on such a `ρ`. -/
noncomputable def mainSum (ω φ : Plane → ℝ) (ρ : ℝ) (b : Drift) : ℝ :=
  ∑ k ∈ S.blocks ρ, S.blockPart ω φ k b

end PlanarDrift.Scales
