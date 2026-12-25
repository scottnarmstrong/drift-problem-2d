module

public import PlanarDrift.Statements.Model.Killed
import PlanarDrift.Proofs.Model.KilledB.Basic
import PlanarDrift.Proofs.Bg.Spaces.Test
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Gradients and Laplacians of compositions and of the comparison function
`cosh(k(y₁-x₁)) + cosh(k(y₂-x₂))` of (5.9), §5.2. -/

public section

open Set Filter Topology
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.KilledB

theorem differentiable_deriv {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv G) :=
  (contDiff_infty_iff_deriv.1 hG).2

theorem fderiv_comp_apply {G : ℝ → ℝ} {h : Plane → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x v : Plane) :
    fderiv ℝ (fun y => G (h y)) x v = deriv G (h x) * fderiv ℝ h x v := by
  have h1 := (hG.differentiable (by simp) (h x)).hasDerivAt.comp_hasFDerivAt x
    (hh.differentiable (by simp) x).hasFDerivAt
  have h2 : fderiv ℝ (fun y => G (h y)) x = _ := h1.fderiv
  rw [h2]
  simp

theorem gradient_comp {G : ℝ → ℝ} {h : Plane → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : Plane) :
    ∇ (fun y => G (h y)) x = deriv G (h x) • ∇ h x := by
  ext i
  rw [PiLp.smul_apply, Spaces.gradient_apply, Spaces.gradient_apply, fderiv_comp_apply hG hh,
    smul_eq_mul]

theorem laplacian_comp {G : ℝ → ℝ} {h : Plane → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : Plane) :
    Δ (fun y => G (h y)) x = deriv (deriv G) (h x) * ‖∇ h x‖ ^ 2 + deriv G (h x) * Δ h x := by
  have hG' := differentiable_deriv hG
  have hd : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞)
      fun y => fderiv ℝ h y (EuclideanSpace.single i 1) := fun i =>
    (hh.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const
  have hc : ContDiff ℝ (⊤ : ℕ∞) fun y => deriv G (h y) := hG'.comp hh
  have hGh : ContDiff ℝ (⊤ : ℕ∞) fun y => G (h y) := hG.comp hh
  rw [laplacian_eq_sum_test (χ := fun y => G (h y)) hGh,
    laplacian_eq_sum_test hh, EuclideanSpace.norm_sq_eq]
  simp only [fderiv_comp_apply hG hh, Fin.sum_univ_two, Spaces.gradient_apply,
    Real.norm_eq_abs, sq_abs]
  rw [fderiv_fun_mul (hc.differentiable (by simp) x) ((hd 0).differentiable (by simp) x),
    fderiv_fun_mul (hc.differentiable (by simp) x) ((hd 1).differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    fderiv_comp_apply hG' hh]
  ring

/-! ### The comparison function -/

/-- `cosh(k(y₁-x₁)) + cosh(k(y₂-x₂))`. -/
noncomputable def coshSum (k : ℝ) (x y : Plane) : ℝ :=
  Real.cosh (k * (y 0 - x 0)) + Real.cosh (k * (y 1 - x 1))

theorem coshSum_self (k : ℝ) (x : Plane) : coshSum k x x = 2 := by
  simp [coshSum]; norm_num

theorem coshSum_pos (k : ℝ) (x y : Plane) : 0 < coshSum k x y :=
  add_pos (Real.cosh_pos _) (Real.cosh_pos _)

theorem cosh_le_coshSum (k : ℝ) (x y : Plane) : Real.cosh (k * (y 0 - x 0)) ≤ coshSum k x y ∧
    Real.cosh (k * (y 1 - x 1)) ≤ coshSum k x y :=
  ⟨le_add_of_nonneg_right (Real.cosh_pos _).le, le_add_of_nonneg_left (Real.cosh_pos _).le⟩

theorem contDiff_coshSum (k : ℝ) (x : Plane) : ContDiff ℝ (⊤ : ℕ∞) (coshSum k x) := by
  have h : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) fun y : Plane => k * (y i - x i) := fun i =>
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const)
  exact (h 0).cosh.add (h 1).cosh

theorem fderiv_coshSum (k : ℝ) (x y v : Plane) : fderiv ℝ (coshSum k x) y v =
    k * Real.sinh (k * (y 0 - x 0)) * v 0 + k * Real.sinh (k * (y 1 - x 1)) * v 1 := by
  have h : ∀ i : Fin 2, HasFDerivAt (fun y : Plane => k * (y i - x i))
      (k • EuclideanSpace.proj (𝕜 := ℝ) i) y := fun i =>
    (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := y)).sub_const (x i)).const_mul k
  have h1 : fderiv ℝ (coshSum k x) y = _ := ((h 0).cosh.add (h 1).cosh).fderiv
  rw [h1]
  simp
  ring

theorem norm_gradient_coshSum_le {k : ℝ} (hk : 0 ≤ k) (x y : Plane) :
    ‖∇ (coshSum k x) y‖ ≤ k * coshSum k x y := by
  have hs : ∀ t : ℝ, Real.sinh t ^ 2 ≤ Real.cosh t ^ 2 := fun t => by
    rw [Real.cosh_sq]; linarith
  have h0 := Real.cosh_pos (k * (y 0 - x 0))
  have h1 := Real.cosh_pos (k * (y 1 - x 1))
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hk (coshSum_pos k x y).le) |>.2
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Spaces.gradient_apply, fderiv_coshSum, Real.norm_eq_abs, sq_abs]
  simp only [coshSum, mul_pow, PiLp.single_apply]
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (hs (k * (y 0 - x 0))) (hs (k * (y 1 - x 1))))
    (sq_nonneg k)
  have h3 := mul_nonneg (sq_nonneg k) (mul_nonneg h0.le h1.le)
  simp
  nlinarith

theorem laplacian_coshSum (k : ℝ) (x y : Plane) :
    Δ (coshSum k x) y = k ^ 2 * coshSum k x y := by
  rw [laplacian_eq_sum_test (contDiff_coshSum k x)]
  have h : ∀ i : Fin 2, HasFDerivAt (fun y : Plane => k * (y i - x i))
      (k • EuclideanSpace.proj (𝕜 := ℝ) i) y := fun i =>
    (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := y)).sub_const (x i)).const_mul k
  have e : ∀ i : Fin 2, (fun y => fderiv ℝ (coshSum k x) y (EuclideanSpace.single i 1)) =
      fun y => k * Real.sinh (k * (y i - x i)) := fun i => by
    funext y
    rw [fderiv_coshSum]
    fin_cases i <;> simp
  have e' : ∀ i : Fin 2, fderiv ℝ (fun y : Plane => k * Real.sinh (k * (y i - x i))) y
      (EuclideanSpace.single i 1) = k ^ 2 * Real.cosh (k * (y i - x i)) := fun i => by
    rw [((h i).sinh.const_mul k).fderiv]
    simp
    ring
  simp only [e, Fin.sum_univ_two, e', coshSum]
  ring

end PlanarDrift.KilledB
