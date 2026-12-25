module

public import PlanarDrift.Proofs.Bg.Spaces.Test
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! The Laplacian of a smooth function on the plane: continuity, and the Laplacian of a product. -/

public section

open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Basic

/-- The Laplacian in the standard coordinates. -/
theorem laplacian_eq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Plane → F)
    (x : Plane) : Δ f x = ∑ i : Fin 2, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp [iteratedFDeriv_two_apply]

/-- The Laplacian of a smooth function is continuous. -/
theorem continuous_laplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Plane → E}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) : Continuous (Δ u) := by
  have h : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 1) (by norm_cast)).continuous_fderiv one_ne_zero
  have e : Δ u = fun x => ∑ i : Fin 2, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) := funext (laplacian_eq_sum u)
  rw [e]
  exact continuous_finsetSum _ fun i _ => (h.clm_apply continuous_const).clm_apply continuous_const

/-- The Laplacian of a product. -/
theorem laplacian_mul {φ ψ : Plane → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) (h' : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (x : Plane) :
    Δ (fun y => φ y * ψ y) x = φ x * Δ ψ x + 2 * ⟪∇ φ x, ∇ ψ x⟫ + ψ x * Δ φ x := by
  have d1 : Differentiable ℝ φ := h.differentiable (by simp)
  have d2 : Differentiable ℝ ψ := h'.differentiable (by simp)
  have e1 : Differentiable ℝ (fderiv ℝ φ) :=
    (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have e2 : Differentiable ℝ (fderiv ℝ ψ) :=
    (h'.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have h1 : fderiv ℝ (fun y => φ y * ψ y) = fun y => φ y • fderiv ℝ ψ y + ψ y • fderiv ℝ φ y :=
    funext fun y => fderiv_fun_mul (d1 y) (d2 y)
  simp only [laplacian_eq_sum, h1]
  have h2 : fderiv ℝ (fun y => φ y • fderiv ℝ ψ y + ψ y • fderiv ℝ φ y) x =
      (φ x • fderiv ℝ (fderiv ℝ ψ) x + (fderiv ℝ φ x).smulRight (fderiv ℝ ψ x)) +
      (ψ x • fderiv ℝ (fderiv ℝ φ) x + (fderiv ℝ ψ x).smulRight (fderiv ℝ φ x)) := by
    exact (((d1 x).hasFDerivAt.smul (e2 x).hasFDerivAt).add
      ((d2 x).hasFDerivAt.smul (e1 x).hasFDerivAt)).fderiv
  rw [h2]
  simp only [PiLp.inner_apply, Spaces.gradient_apply, Fin.sum_univ_two, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  ring

end PlanarDrift.Basic
