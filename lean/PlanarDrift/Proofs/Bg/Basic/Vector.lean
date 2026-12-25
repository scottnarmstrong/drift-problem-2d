module

public import PlanarDrift.Defs.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Elementary facts on the vectors of the plane, used in many sections of the paper: the norm
from the coordinates, the inner product and the measurability of the coordinates. -/

public section

open scoped RealInnerProductSpace

namespace PlanarDrift.Basic

/-- A vector with coordinates of size at most `K` has norm at most `2K`. -/
theorem norm_le_two_mul {v : Plane} {K : ℝ} (h : ∀ i, |v i| ≤ K) : ‖v‖ ≤ 2 * K := by
  have h1 : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext j; fin_cases j <;> simp
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  linarith [h 0, h 1]

/-- The inner product in coordinates. -/
theorem inner_eq_sum (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- The coordinates are measurable. -/
theorem measurable_coord (i : Fin 2) : Measurable fun x : Plane => x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

end PlanarDrift.Basic
