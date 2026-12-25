module

public import PlanarDrift.Proofs.Residual.Comparison.Parts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import PlanarDrift.Proofs.Residual.LeadingA.Operator

/-! The operator `𝓑φ = φ - Δφ - (σ-1)∇∇·φ` of §11.1: with `Δφ = ∇∇·φ + J∇curl φ` for a field `φ` of
class `C²`, its integral against a field of class `C¹` is an integral of `∇·φ` and `curl φ`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Comparison

open Spaces

lemma laplacian_eq_snd (φ : Plane → Plane) (x : Plane) :
    Δ φ x = fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp [Fin.sum_univ_two, iteratedFDeriv_two_apply]

section Second

variable {φ : Plane → Plane}

lemma contDiff_fderiv (h : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (fderiv ℝ φ) :=
  h.fderiv_right (by norm_num)

lemma fderiv_entry (h : ContDiff ℝ 2 φ) (x v w : Plane) (i : Fin 2) :
    fderiv ℝ (fun y => fderiv ℝ φ y v i) x w = fderiv ℝ (fderiv ℝ φ) x w v i := by
  have hd := (contDiff_fderiv h).differentiable one_ne_zero x
  have h1 : DifferentiableAt ℝ (fun y => fderiv ℝ φ y v) x := hd.clm_apply (by fun_prop)
  rw [fderiv_apply_coord h1, fderiv_clm_apply hd (by fun_prop)]
  simp

lemma contDiff_entry (h : ContDiff ℝ 2 φ) (v : Plane) (i : Fin 2) :
    ContDiff ℝ 1 fun y => fderiv ℝ φ y v i :=
  contDiff_coord ((contDiff_fderiv h).clm_apply contDiff_const) i

lemma contDiff_divergence (h : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (divergence φ) :=
  (contDiff_entry h _ 0).add (contDiff_entry h _ 1)

lemma contDiff_curl (h : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (curl φ) :=
  (contDiff_entry h _ 1).sub (contDiff_entry h _ 0)

lemma fderiv_divergence (h : ContDiff ℝ 2 φ) (x w : Plane) :
    fderiv ℝ (divergence φ) x w =
      fderiv ℝ (fderiv ℝ φ) x w (EuclideanSpace.single 0 1) 0 +
        fderiv ℝ (fderiv ℝ φ) x w (EuclideanSpace.single 1 1) 1 := by
  rw [← fderiv_entry h, ← fderiv_entry h]
  have := fderiv_add ((contDiff_entry h (EuclideanSpace.single 0 1) 0).differentiable
    one_ne_zero x) ((contDiff_entry h (EuclideanSpace.single 1 1) 1).differentiable one_ne_zero x)
  exact congrArg (fun L => L w) this

lemma fderiv_curl (h : ContDiff ℝ 2 φ) (x w : Plane) :
    fderiv ℝ (curl φ) x w =
      fderiv ℝ (fderiv ℝ φ) x w (EuclideanSpace.single 0 1) 1 -
        fderiv ℝ (fderiv ℝ φ) x w (EuclideanSpace.single 1 1) 0 := by
  rw [← fderiv_entry h, ← fderiv_entry h]
  have := fderiv_sub ((contDiff_entry h (EuclideanSpace.single 0 1) 1).differentiable
    one_ne_zero x) ((contDiff_entry h (EuclideanSpace.single 1 1) 0).differentiable one_ne_zero x)
  exact congrArg (fun L => L w) this

/-- `Δφ = ∇∇·φ + J∇curl φ`. -/
lemma laplacian_eq (h : ContDiff ℝ 2 φ) (x : Plane) :
    Δ φ x = ∇ (divergence φ) x + rot (∇ (curl φ) x) := by
  have hs : fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) :=
    (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  rw [laplacian_eq_snd]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, rot_apply_zero, gradient_apply, fderiv_divergence h,
      fderiv_curl h, hs]
    ring
  · simp only [Fin.mk_one, PiLp.add_apply, rot_apply_one, gradient_apply, fderiv_divergence h,
      fderiv_curl h, hs]
    ring

lemma resolventOp_eq (h : ContDiff ℝ 2 φ) (σ : ℝ) (x : Plane) :
    resolventOp σ φ x = φ x - σ • ∇ (divergence φ) x - rot (∇ (curl φ) x) := by
  rw [resolventOp, laplacian_eq h]
  module

lemma hasCompactSupport_div (hc : HasCompactSupport φ) : HasCompactSupport (divergence φ) :=
  hc.mono' ((subset_tsupport _).trans (tsupport_divergence φ))

lemma hasCompactSupport_curl (hc : HasCompactSupport φ) : HasCompactSupport (curl φ) :=
  hc.mono' ((subset_tsupport _).trans (tsupport_curl φ))

/-- `∫ e·𝓑φ = ∫ (e·φ + σ ∇·e ∇·φ + curl e curl φ)`. -/
lemma integral_resolventOp {V : Set Plane} (hV : IsOpen V) (hb : Bornology.IsBounded V)
    {e : Plane → Plane} (he : ContDiff ℝ 1 e) (h : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ V) (σ : ℝ) :
    ∫ x in V, ⟪e x, resolventOp σ φ x⟫ =
      ∫ x in V, (⟪e x, φ x⟫ + σ * divergence e x * divergence φ x + curl e x * curl φ x) := by
  have hd := isH10_of_contDiff hV (contDiff_divergence h) (hasCompactSupport_div hc)
    ((tsupport_divergence φ).trans hs)
  have hr := isH10_of_contDiff hV (contDiff_curl h) (hasCompactSupport_curl hc)
    ((tsupport_curl φ).trans hs)
  have h1 := integral_inner_grad hV hb he hd
  have h2 := integral_inner_grad hV hb (contDiff_rot he) hr
  have me := memLp_of_continuous hV hb he.continuous 2
  have mr := memLp_of_continuous hV hb (contDiff_rot he).continuous 2
  have mφ := memLp_of_continuous hV hb h.continuous 2
  have mde := memLp_of_continuous hV hb (continuous_divergence he) 2
  have mce := memLp_of_continuous hV hb (continuous_curl he) 2
  have i1 : Integrable (fun x => divergence e x * divergence φ x) (volume.restrict V) :=
    integrable_mul mde hd.memLp
  have i2 : Integrable (fun x => curl e x * curl φ x) (volume.restrict V) :=
    integrable_mul mce hr.memLp
  have e1 : ∀ x, ⟪e x, resolventOp σ φ x⟫ =
      ⟪e x, φ x⟫ - σ * ⟪e x, ∇ (divergence φ) x⟫ + ⟪rot (e x), ∇ (curl φ) x⟫ := fun x => by
    rw [resolventOp_eq h, inner_sub_right, inner_sub_right, inner_smul_right, inner_rot_comm,
      real_inner_comm (e x) (rot _)]
    ring
  have e2 : ∀ x, divergence (fun y => rot (e y)) x * curl φ x = -(curl e x * curl φ x) :=
    fun x => by rw [divergence_rot (he.differentiable one_ne_zero x)]; ring
  simp only [e2, integral_neg, neg_neg] at h2
  have a1 := integral_lin (integrable_inner me mφ) (integrable_inner me hd.gradMemLp)
    (integrable_inner mr hr.gradMemLp) (-σ) 1
  have a2 := integral_lin (integrable_inner me mφ) i1 i2 σ 1
  rw [h1, h2] at a1
  calc _ = ∫ x in V, (⟪e x, φ x⟫ + -σ * ⟪e x, ∇ (divergence φ) x⟫ +
        1 * ⟪rot (e x), ∇ (curl φ) x⟫) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [e1]; ring
    _ = ∫ x in V, (⟪e x, φ x⟫ + σ * (divergence e x * divergence φ x) +
        1 * (curl e x * curl φ x)) := by rw [a1, a2]; ring
    _ = _ := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only; ring

end Second

end PlanarDrift.Comparison
