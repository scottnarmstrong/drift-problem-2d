module

public import PlanarDrift.Proofs.Bg.Kernels.HeatBasic
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! For the targets `Bg.LayerCutoff` and `Bg.MollifyLaplace` (§13.3): the scaled mollifier of
radius `h` in the plane, and the derivatives of a convolution with a smooth kernel. -/

public section

open MeasureTheory Set
open scoped Laplacian Convolution

namespace PlanarDrift.LayerCutoff

/-- The fixed bump of radius one, with integral one. -/
@[expose] noncomputable def unitKernel : Plane → ℝ :=
  (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : Plane)).normed volume

/-- The mollifier of radius `h`. -/
@[expose] noncomputable def kernel (h : ℝ) (y : Plane) : ℝ := (h ^ 2)⁻¹ * unitKernel (h⁻¹ • y)

theorem contDiff_unitKernel : ContDiff ℝ (⊤ : ℕ∞) unitKernel :=
  ContDiffBump.contDiff_normed _

theorem hasCompactSupport_unitKernel : HasCompactSupport unitKernel :=
  ContDiffBump.hasCompactSupport_normed _

theorem contDiff_kernel (h : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (kernel h) :=
  contDiff_const.mul (contDiff_unitKernel.comp (contDiff_id.const_smul h⁻¹))

theorem kernel_nonneg (h : ℝ) (y : Plane) : 0 ≤ kernel h y :=
  mul_nonneg (by positivity) (ContDiffBump.nonneg_normed _ _)

theorem norm_lt_of_kernel_ne_zero {h : ℝ} (hh : 0 < h) {y : Plane} (hy : kernel h y ≠ 0) :
    ‖y‖ < h := by
  have h1 : h⁻¹ • y ∈ Function.support unitKernel := right_ne_zero_of_mul hy
  rw [unitKernel, ContDiffBump.support_normed_eq, mem_ball_zero_iff, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 hh)] at h1
  change h⁻¹ * ‖y‖ < 1 at h1
  rwa [inv_mul_lt_iff₀ hh, mul_one] at h1

theorem hasCompactSupport_kernel {h : ℝ} (hh : 0 < h) : HasCompactSupport (kernel h) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) h)
    fun y hy => ?_
  rw [mem_closedBall_zero_iff]
  exact (norm_lt_of_kernel_ne_zero hh hy).le

theorem integrable_kernel {h : ℝ} (hh : 0 < h) : Integrable (kernel h) :=
  (contDiff_kernel h).continuous.integrable_of_hasCompactSupport (hasCompactSupport_kernel hh)

/-- The integral of a function of `y / h`, divided by `h²`. -/
theorem integral_scale {h : ℝ} (hh : 0 < h) (g : Plane → ℝ) :
    ∫ y, (h ^ 2)⁻¹ * g (h⁻¹ • y) = ∫ y, g y := by
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume g hh.le,
    finrank_euclideanSpace_fin, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

theorem integral_kernel {h : ℝ} (hh : 0 < h) : ∫ y, kernel h y = 1 := by
  unfold kernel
  rw [integral_scale hh]
  exact ContDiffBump.integral_normed _

/-- The derivative in the direction `v`. -/
@[expose] noncomputable def dirD (g : Plane → ℝ) (v : Plane) : Plane → ℝ := fun y => fderiv ℝ g y v

theorem contDiff_dirD {g : Plane → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (dirD g v) :=
  (hg.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const

theorem hasCompactSupport_dirD {g : Plane → ℝ} (hc : HasCompactSupport g) (v : Plane) :
    HasCompactSupport (dirD g v) :=
  hc.fderiv_apply ℝ v

theorem laplacian_eq_sum_dirD {g : Plane → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (y : Plane) :
    Δ g y = ∑ i : Fin 2,
      dirD (dirD g (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) y := by
  rw [Basic.laplacian_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero y
  change _ = fderiv ℝ (fun z => fderiv ℝ g z (EuclideanSpace.single i 1)) y
    (EuclideanSpace.single i 1)
  rw [fderiv_clm_apply h0 (differentiableAt_const _)]
  simp

theorem hasCompactSupport_laplacian {g : Plane → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) : HasCompactSupport (Δ g) := by
  have e : Δ g = fun y => ∑ i : Fin 2,
      dirD (dirD g (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) y :=
    funext (laplacian_eq_sum_dirD hg)
  rw [e]
  simp only [Fin.sum_univ_two]
  exact (hasCompactSupport_dirD (hasCompactSupport_dirD hc _) _).add
    (hasCompactSupport_dirD (hasCompactSupport_dirD hc _) _)

/-- The convolution `f ⋆ g` of two real functions on the plane. -/
@[expose] noncomputable def conv (f g : Plane → ℝ) : Plane → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g

theorem conv_apply (f g : Plane → ℝ) (x : Plane) : conv f g x = ∫ t, f t * g (x - t) := rfl

theorem conv_apply_swap (f g : Plane → ℝ) (x : Plane) : conv f g x = ∫ t, f (x - t) * g t := by
  unfold conv
  rw [convolution_eq_swap]
  rfl

theorem contDiff_conv {f g : Plane → ℝ} (hf : LocallyIntegrable f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) :
    ContDiff ℝ (⊤ : ℕ∞) (conv f g) :=
  hc.contDiff_convolution_right _ hf hg

theorem integrable_conv {f g : Plane → ℝ} (hf : LocallyIntegrable f)
    (hg : Continuous g) (hc : HasCompactSupport g) (x : Plane) :
    Integrable fun t => f t * g (x - t) :=
  hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf hg x

theorem dirD_conv {f g : Plane → ℝ} (hf : LocallyIntegrable f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) (v : Plane) : dirD (conv f g) v = conv f (dirD g v) := by
  funext x
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
  change fderiv ℝ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x v = _
  rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hg1 x).fderiv,
    convolution_precompR_apply _ hf (hc.fderiv ℝ) (hg1.continuous_fderiv one_ne_zero)]
  rfl

theorem laplacian_conv {f g : Plane → ℝ} (hf : LocallyIntegrable f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) (x : Plane) :
    Δ (conv f g) x = ∫ t, f t * Δ g (x - t) := by
  rw [laplacian_eq_sum_dirD (contDiff_conv hf hg hc)]
  simp only [laplacian_eq_sum_dirD hg, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [dirD_conv hf hg hc, dirD_conv hf (contDiff_dirD hg _) (hasCompactSupport_dirD hc _),
      conv_apply]
  · intro i _
    exact integrable_conv hf (contDiff_dirD (contDiff_dirD hg _) _).continuous
      (hasCompactSupport_dirD (hasCompactSupport_dirD hc _) _) x

end PlanarDrift.LayerCutoff
