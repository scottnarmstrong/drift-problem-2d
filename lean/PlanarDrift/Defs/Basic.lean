module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The plane, the rotation `J`, squares with sides parallel to the axes, the unit cell and the
lattice (§1.1, §1.8, §§3–3.1). -/

@[expose] public section

namespace PlanarDrift

/-- The plane with the Euclidean norm. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The counterclockwise rotation by a quarter turn, `J (x₁, x₂) = (-x₂, x₁)`. -/
noncomputable def rot (x : Plane) : Plane := WithLp.toLp 2 ![-x 1, x 0]

/-- The open square with centre `z` and side `l`, sides parallel to the axes. -/
def openSquare (z : Plane) (l : ℝ) : Set Plane := {x | ∀ i, |x i - z i| < l / 2}

/-- The half-open unit square `[0,1)²`. -/
def unitCell : Set Plane := {x | ∀ i, 0 ≤ x i ∧ x i < 1}

/-- The point of `ℤ²` with the given coordinates. -/
noncomputable def latticePoint (z : Fin 2 → ℤ) : Plane := WithLp.toLp 2 fun i => (z i : ℝ)

end PlanarDrift
