module

public import PlanarDrift.Defs.Sobolev
public import Mathlib.Algebra.BigOperators.Finprod

/-! Two facts on functions with compact support in the plane, for Section 13. -/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace PlanarDrift

/-- The Riemann sums over `hℤ²` converge, §13.2: `h² ∑_z f(hz) → ∫ f` as `h → 0` for a continuous
`f` with compact support. The sum is finite.

Proof: the integral is the sum of the integrals over the squares `hz + [0,h)²`; `f` is uniformly
continuous, and at most `C h⁻²` squares meet a bounded set. Close:
`Proofs/Flow/CouplingB/CellSum.lean` and `Proofs/Residual/SumCov/Lattice.lean`. -/
def Bg.RiemannSum.Stmt : Prop :=
  ∀ f : Plane → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun h : ℝ => h ^ 2 * ∑ᶠ z : Fin 2 → ℤ, f (h • latticePoint z)) (𝓝[>] 0)
      (𝓝 (∫ x, f x))

/-- The functions which vanish near the origin are dense, §13.2: every `φ ∈ C_c^∞(ℝ²)` is the limit
in `L²` of functions of this kind.

Proof: `ψ = φ (1 - χ(·/c))` with a cut-off `χ` (`ContDiffBump`); `|φ - ψ| ≤ sup |φ|` in a disk of
radius `2c`, and zero elsewhere. -/
def Bg.CutOrigin.Stmt : Prop :=
  ∀ φ : Plane → ℝ, IsTest univ φ → ∀ ε : ℝ, 0 < ε → ∃ ψ : Plane → ℝ, IsTest univ ψ ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x ∈ Metric.ball (0 : Plane) c, ψ x = 0) ∧ ∫ x, (φ x - ψ x) ^ 2 ≤ ε

end PlanarDrift
