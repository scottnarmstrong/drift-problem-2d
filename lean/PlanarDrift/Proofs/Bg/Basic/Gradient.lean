module

public import PlanarDrift.Defs.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Elementary facts on derivatives of functions and fields on the plane, used in many sections of
the paper: the gradient of a `C¹` function, its norm, and derivatives by coordinates. -/

public section

open scoped Gradient

namespace PlanarDrift.Basic

/-- The gradient of a function of class `C¹` is continuous. -/
theorem continuous_gradient {u : Plane → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (∇ u) :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hu.continuous_fderiv one_ne_zero)

/-- The gradient and the derivative have the same norm. -/
theorem norm_gradient_eq (f : Plane → ℝ) (x : Plane) : ‖∇ f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-- The gradient and the derivative of order one have the same norm. -/
theorem norm_gradient_eq_iteratedFDeriv (f : Plane → ℝ) (x : Plane) :
    ‖∇ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [norm_iteratedFDeriv_one, norm_gradient_eq]

/-- The derivative of a field, one coordinate at a time. -/
theorem fderiv_apply_coord {e : Plane → Plane} (he : ContDiff ℝ 1 e) (x v : Plane) (i : Fin 2) :
    fderiv ℝ e x v i = fderiv ℝ (fun y => e y i) x v := by
  have h1 := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp x
    (he.differentiable one_ne_zero x).hasFDerivAt
  have h2 : fderiv ℝ (fun y => e y i) x = _ := h1.fderiv
  rw [h2]
  rfl

end PlanarDrift.Basic
