module

public import PlanarDrift.Statements.Bg.Kernels
public import PlanarDrift.Proofs.Process.Particle.Generator
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The smooth bounded solution `u` of `θu - Δu = g` for a test function `g`, from the statements
`Bg.YukawaBasic.Stmt` and `Bg.YukawaConv.Stmt` on the kernel of `(θ-Δ)⁻¹`. Used for
`Process.ResolventLawUnique` (§1.4). -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient Laplacian Convolution

namespace PlanarDrift.Particle

variable {K g : Plane → ℝ}

private noncomputable def conv (K g : Plane → ℝ) : Plane → ℝ :=
  K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g

private theorem conv_apply (K g : Plane → ℝ) (x : Plane) :
    conv K g x = ∫ y, K (x - y) * g y := by
  rw [conv, convolution_def, ← integral_sub_left_eq_self _ volume x]
  simp

private theorem contDiff_conv (hK : Integrable K) (hg : IsTest univ g) :
    ContDiff ℝ (⊤ : ℕ∞) (conv K g) :=
  hg.compact.contDiff_convolution_right _ hK.locallyIntegrable hg.contDiff

private theorem isTest_fderiv (hg : IsTest univ g) (v : Plane) :
    IsTest univ fun x => fderiv ℝ g x v :=
  ⟨(hg.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const,
    hg.hasCompactSupport_fderiv_apply v, subset_univ _⟩

private theorem fderiv_conv (hK : Integrable K) (hg : IsTest univ g) (x v : Plane) :
    fderiv ℝ (conv K g) x v = conv K (fun y => fderiv ℝ g y v) x := by
  have hc : ContDiff ℝ 1 g := hg.contDiff.of_le (by simp)
  have h := hg.compact.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hK.locallyIntegrable hc x
  have he := (hg.compact.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR Plane) hK.locallyIntegrable
    (hc.continuous_fderiv one_ne_zero) x
  unfold conv
  rw [h.fderiv, convolution_def, convolution_def, ContinuousLinearMap.integral_apply he]
  rfl

private theorem laplacian_conv (hK : Integrable K) (hg : IsTest univ g) (x : Plane) :
    Δ (conv K g) x = conv K (Δ g) x := by
  have h2 : ∀ (f : Plane → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → ∀ x v : Plane,
      fderiv ℝ (fderiv ℝ f) x v v = fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
    intro f hf x v
    have h0 : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
    rw [fderiv_clm_apply h0 (differentiableAt_const v)]
    simp
  have h3 : ∀ v : Plane, fderiv ℝ (fderiv ℝ (conv K g)) x v v =
      conv K (fun y => fderiv ℝ (fderiv ℝ g) y v v) x := by
    intro v
    rw [h2 _ (contDiff_conv hK hg), funext fun y => fderiv_conv hK hg y v,
      fderiv_conv hK (isTest_fderiv hg v)]
    simp only [h2 g hg.contDiff]
  have hi : ∀ v : Plane, Integrable fun y => K (x - y) * fderiv ℝ (fderiv ℝ g) y v v := by
    intro v
    simp only [h2 g hg.contDiff]
    have ht := isTest_fderiv (isTest_fderiv hg v) v
    obtain ⟨C, _, hC⟩ := exists_bound ht
    exact (hK.comp_sub_left x).mul_bdd (c := C) ht.continuous.aestronglyMeasurable
      (.of_forall fun y => (hC y).1)
  simp only [Basic.laplacian_eq_sum (conv K g), h3, conv_apply, Basic.laplacian_eq_sum g,
    Fin.sum_univ_two, mul_add]
  exact (integral_add (hi _) (hi _)).symm

/-- The smooth bounded solution of `θu - Δu = g`. -/
theorem exists_smooth_solution (hB : Bg.YukawaBasic.Stmt) (hC : Bg.YukawaConv.Stmt) {θ : ℝ}
    (hθ : 0 < θ) (hg : IsTest univ g) {B : ℝ} (hgB : ∀ x, |g x| ≤ B) :
    ∃ u : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) u ∧ (∀ x, θ * u x - Δ u x = g x) ∧
      (∀ x, |u x| ≤ B / θ) ∧ ∀ x, ‖∇ u x‖ ≤ B * (Real.pi / 2 / √θ) := by
  have hK : Integrable (yukawa θ) := (hB θ hθ).2.2.1
  obtain ⟨-, h1, -, h2, -⟩ := (hC θ hθ).1 g (conv (yukawa θ) g) B
    hg.continuous.aestronglyMeasurable (.of_forall hgB) (conv_apply _ _)
  refine ⟨conv (yukawa θ) g, contDiff_conv hK hg, fun x => ?_, h1, h2⟩
  have hi : ∀ f : Plane → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
      Integrable fun y => yukawa θ (x - y) * f y := fun f hf ⟨C, hfC⟩ =>
    (hK.comp_sub_left x).mul_bdd (c := C) hf.aestronglyMeasurable (.of_forall hfC)
  obtain ⟨C, _, hb⟩ := exists_bound hg
  rw [laplacian_conv hK hg, conv_apply, conv_apply, ← integral_const_mul,
    ← integral_sub ((hi g hg.continuous ⟨C, fun x => (hb x).1⟩).const_mul θ)
      (hi _ (Basic.continuous_laplacian hg.contDiff) ⟨C, fun x => (hb x).2.2⟩),
    ← (hC θ hθ).2 g hg x]
  exact integral_congr_ae (.of_forall fun y => by ring)

end PlanarDrift.Particle
