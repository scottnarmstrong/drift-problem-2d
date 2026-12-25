module

public import PlanarDrift.Proofs.Model.Gauge.H2Loc
public import PlanarDrift.Statements.Bg.Kernels
import PlanarDrift.Proofs.Bg.Elementary.Cutoff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! The convolution `w = Y * F` of the kernel `Y` of `(Λ-Δ)⁻¹` with a bounded function `F`
(§5.1, §6.1), and its derivatives: they are continuous and in `H¹_loc`, and they solve
`(Λ-Δ)∂ᵢw = ∂ᵢF` in the sense of distributions. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.GaugeLemmas

open Spaces

/-- `(Λ-Δ)⁻¹F`. -/
@[expose] noncomputable def conv (Λ : ℝ) (F : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y, yukawa Λ (x - y) * F y

/-- A bounded measurable function times a test function is integrable. -/
theorem integrable_mul_test {f φ : Plane → ℝ} {B : ℝ} (hf : AEStronglyMeasurable f volume)
    (hB : ∀ᵐ x, |f x| ≤ B) (hφ : IsTest univ φ) : Integrable fun x => f x * φ x :=
  (hφ.continuous.integrable_of_hasCompactSupport hφ.compact).bdd_mul hf hB

theorem integrable_cont_mul_test {f φ : Plane → ℝ} (hf : Continuous f) (hφ : IsTest univ φ) :
    Integrable fun x => f x * φ x :=
  (hf.mul hφ.continuous).integrable_of_hasCompactSupport hφ.compact.mul_left

section Conv

variable {Λ B : ℝ} {F : Plane → ℝ}

theorem contDiff_conv (h : Bg.YukawaConv.Stmt) (hΛ : 0 < Λ) (hF : AEStronglyMeasurable F volume)
    (hB : ∀ᵐ x, |F x| ≤ B) : ContDiff ℝ 1 (conv Λ F) :=
  ((h Λ hΛ).1 F (conv Λ F) B hF hB fun _ => rfl).1

theorem abs_conv_le (h : Bg.YukawaConv.Stmt) (hΛ : 0 < Λ) (hF : AEStronglyMeasurable F volume)
    (hB : ∀ᵐ x, |F x| ≤ B) (x : Plane) : |conv Λ F x| ≤ B / Λ :=
  ((h Λ hΛ).1 F (conv Λ F) B hF hB fun _ => rfl).2.1 x

theorem gradient_conv (h : Bg.YukawaConv.Stmt) (hΛ : 0 < Λ) (hF : AEStronglyMeasurable F volume)
    (hB : ∀ᵐ x, |F x| ≤ B) (x : Plane) :
    ∇ (conv Λ F) x = ∫ y, F y • ∇ (yukawa Λ) (x - y) :=
  ((h Λ hΛ).1 F (conv Λ F) B hF hB fun _ => rfl).2.2.1 x

theorem norm_gradient_conv_le (h : Bg.YukawaConv.Stmt) (hΛ : 0 < Λ)
    (hF : AEStronglyMeasurable F volume) (hB : ∀ᵐ x, |F x| ≤ B) (x : Plane) :
    ‖∇ (conv Λ F) x‖ ≤ B * (Real.pi / 2 / √Λ) :=
  ((h Λ hΛ).1 F (conv Λ F) B hF hB fun _ => rfl).2.2.2.1 x

/-- The equation, with the two terms separated. -/
theorem conv_weak (h : Bg.YukawaConv.Stmt) (hΛ : 0 < Λ) (hF : AEStronglyMeasurable F volume)
    (hB : ∀ᵐ x, |F x| ≤ B) {φ : Plane → ℝ} (hφ : IsTest univ φ) :
    ∫ x, ⟪∇ (conv Λ F) x, ∇ φ x⟫ =
      (∫ x, F x * φ x) - Λ * ∫ x, conv Λ F x * φ x := by
  have h1 := ((h Λ hΛ).1 F (conv Λ F) B hF hB fun _ => rfl).2.2.2.2 φ hφ
  have hw := contDiff_conv h hΛ hF hB
  have i1 : Integrable fun x => Λ * (conv Λ F x * φ x) :=
    (integrable_cont_mul_test hw.continuous hφ).const_mul Λ
  have i2 : Integrable fun x => ⟪∇ (conv Λ F) x, ∇ φ x⟫ := by
    refine ((Basic.continuous_gradient hw).inner
        hφ.continuous_gradient).integrable_of_hasCompactSupport
      (hφ.hasCompactSupport_gradient.mono' fun x hx => ?_)
    refine subset_tsupport _ fun h0 => hx ?_
    simp [h0]
  rw [integral_add i1 i2, integral_const_mul] at h1
  linarith

/-- The derivatives of the convolution are in `H¹_loc`. -/
theorem exists_isH1Loc_conv (h : Bg.YukawaConv.Stmt) (hΛ : 0 < Λ)
    (hF : AEStronglyMeasurable F volume) (hB : ∀ᵐ x, |F x| ≤ B) (i : Fin 2) :
    ∃ p, IsH1Loc univ (fun x => ∇ (conv Λ F) x i) p := by
  have hw := contDiff_conv h hΛ hF hB
  refine exists_isH1Loc_deriv (f := fun x => F x - Λ * conv Λ F x) (B := B + Λ * (B / Λ)) hw
    (hF.sub (hw.continuous.aestronglyMeasurable.const_mul Λ)) ?_ (fun φ hφ => ?_) i
  · filter_upwards [hB] with x hx
    refine (abs_sub _ _).trans (add_le_add hx ?_)
    rw [abs_mul, abs_of_pos hΛ]
    exact mul_le_mul_of_nonneg_left (abs_conv_le h hΛ hF hB x) hΛ.le
  · rw [conv_weak h hΛ hF hB hφ, ← integral_const_mul,
      ← integral_sub (integrable_mul_test hF hB hφ)
        ((integrable_cont_mul_test hw.continuous hφ).const_mul Λ)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    ring

private theorem deriv_comm {φ : Plane → ℝ} (hφ : IsTest univ φ) (i j : Fin 2) (x : Plane) :
    fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) := by
  have h0 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.contDiff.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero x
  have h (v w : Plane) : fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fderiv ℝ φ) x w v := by
    rw [fderiv_clm_apply h0 (differentiableAt_const v)]; simp
  rw [h, h]
  have h2 : IsSymmSndFDerivAt ℝ φ x :=
    (hφ.contDiff.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  exact h2 _ _

private theorem lap2_deriv {φ : Plane → ℝ} (hφ : IsTest univ φ) (i : Fin 2) (x : Plane) :
    lap2 (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x =
      fderiv ℝ (lap2 φ) x (EuclideanSpace.single i 1) := by
  have e : lap2 φ = fun y => ∑ j : Fin 2, fderiv ℝ
      (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) y (EuclideanSpace.single j 1) := rfl
  rw [e, fderiv_fun_sum fun j _ => (isTest_deriv (isTest_deriv hφ j) j).differentiable x,
    _root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deriv_comm (isTest_deriv hφ j) j i, funext fun y => deriv_comm hφ i j y]

/-- `(Λ-Δ)∂ᵢw = ∂ᵢF` in the sense of distributions, for `w = (Λ-Δ)⁻¹F`. -/
theorem conv_deriv_weak (h : Bg.YukawaConv.Stmt) (hΛ : 0 < Λ) (hF : AEStronglyMeasurable F volume)
    (hB : ∀ᵐ x, |F x| ≤ B) (i : Fin 2) {φ : Plane → ℝ} (hφ : IsTest univ φ) :
    -∫ x, ∇ (conv Λ F) x i * lap2 φ x =
      -(∫ x, F x * fderiv ℝ φ x (EuclideanSpace.single i 1)) -
        Λ * ∫ x, ∇ (conv Λ F) x i * φ x := by
  have hw := contDiff_conv h hΛ hF hB
  have dw := hw.differentiable one_ne_zero
  have ci : Continuous fun x => fderiv ℝ (conv Λ F) x (EuclideanSpace.single i 1) :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hl : IsTest univ (lap2 φ) := by
    have h2 := (isTest_deriv (isTest_deriv hφ 0) 0).add (isTest_deriv (isTest_deriv hφ 1) 1)
    have e : lap2 φ = _ := funext fun x => Fin.sum_univ_two _
    rw [e]
    exact h2
  have parts {ψ : Plane → ℝ} (hψ : IsTest univ ψ) :
      ∫ x, conv Λ F x * fderiv ℝ ψ x (EuclideanSpace.single i 1) =
        -∫ x, ∇ (conv Λ F) x i * ψ x := by
    simp only [gradient_apply]
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (integrable_cont_mul_test ci hψ)
      (integrable_cont_mul_test hw.continuous (isTest_deriv hψ i))
      (integrable_cont_mul_test hw.continuous hψ) (fun x _ => dw x)
      (fun x _ => hψ.differentiable x)
  have e1 := conv_weak h hΛ hF hB (isTest_deriv hφ i)
  have e2 := parts hφ
  have e3 := parts hl
  have e4 : ∫ x, ⟪∇ (conv Λ F) x, ∇ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x⟫ =
      -∫ x, conv Λ F x * lap2 (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x := by
    have hχ := isTest_deriv hφ i
    obtain ⟨C, hC⟩ := Bg.Cutoff.proof
    obtain ⟨R, hR0, hR⟩ := exists_subset_openSquare hχ.compact.isBounded
    obtain ⟨ζ, hζ, -, hζ1, -⟩ := hC 0 R (R + 1) hR0.le (by linarith)
    have hζu : IsTest univ ζ := hζ.mono (subset_univ _)
    have h1 := integral_grad_grad (h := fun x => ζ x * conv Λ F x)
      ((hζu.contDiff.of_le (by exact_mod_cast le_top)).mul hw) hζu.compact.mul_right hχ
    have hone (x : Plane) (hx : x ∈ openSquare 0 R) : ζ =ᶠ[nhds x] fun _ => 1 := by
      filter_upwards [(isOpen_openSquare _ _).mem_nhds hx] with y hy using
        hζ1 y fun j => (hy j).le
    convert h1 using 1
    · refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ openSquare (0 : Plane) R
      · have h3 : (fun x => ζ x * conv Λ F x) =ᶠ[nhds x] conv Λ F := by
          filter_upwards [hone x hx] with y hy
          rw [hy, one_mul]
        have h4 : ∇ (fun x => ζ x * conv Λ F x) x = ∇ (conv Λ F) x := by
          rw [gradient, gradient, h3.fderiv_eq]
        simp only [h4]
      · have h5 : ∇ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x = 0 :=
          (IsTest.gradient_eq_zero_of_notMem ⟨hχ.contDiff, hχ.compact, hR⟩ hx)
        simp only [h5, inner_zero_right]
    · congr 1
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ openSquare (0 : Plane) R
      · simp only [(hone x hx).eq_of_nhds, one_mul]
      · have h5 : lap2 (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x = 0 := by
          have hχR : IsTest (openSquare 0 R) (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) :=
            ⟨hχ.contDiff, hχ.compact, hR⟩
          refine Finset.sum_eq_zero fun j _ => ?_
          have hs : tsupport (fun y => fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1))
              y (EuclideanSpace.single j 1)) ⊆ openSquare 0 R :=
            (tsupport_fderiv_apply_subset ℝ _).trans hR
          rw [IsTest.fderiv_eq_zero_of_notMem ⟨(isTest_deriv hχ j).contDiff,
            (isTest_deriv hχ j).compact, hs⟩ hx]
          rfl
        simp only [h5, mul_zero]
  simp only [lap2_deriv hφ i] at e4
  rw [e2] at e1
  linarith

end Conv

end PlanarDrift.GaugeLemmas
