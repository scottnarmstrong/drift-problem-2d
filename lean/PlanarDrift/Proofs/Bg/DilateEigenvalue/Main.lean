module

public import PlanarDrift.Statements.Bg.Eigenvalue
public import PlanarDrift.Proofs.Bg.Spaces.Facts

/-! `Bg.DilateEigenvalue`: the change of units `x = K y` for the first eigenvalue, §4.6 and §13.3.
The map `u ↦ u(K·)` carries eigenfunctions of `U` to eigenfunctions of `K⁻¹U`, with the eigenvalue
multiplied by `K²`; the same with `K⁻¹` gives minimality. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace Pointwise

namespace PlanarDrift

namespace DilateEigenvalue

/-- The gradient of `y ↦ φ (c • y)`. -/
private theorem gradient_comp_smul {φ : Plane → ℝ} (hφ : Differentiable ℝ φ) (c : ℝ) (y : Plane) :
    ∇ (fun y => φ (c • y)) y = c • ∇ φ (c • y) := by
  have h1 : HasFDerivAt (fun y : Plane => c • y) (c • ContinuousLinearMap.id ℝ Plane) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).const_smul c
  have h2 := (hφ (c • y)).hasFDerivAt.comp y h1
  have h3 : fderiv ℝ (fun y => φ (c • y)) y = c • fderiv ℝ φ (c • y) := by
    refine h2.fderiv.trans ?_
    ext v
    simp
  rw [gradient, h3, map_smul]
  rfl

/-- A test function of `K⁻¹U`, read in `U`. -/
private theorem isTest_comp_inv {U : Set Plane} {K : ℝ} (hK : K ≠ 0) {φ : Plane → ℝ}
    (hφ : IsTest ((fun y : Plane => K • y) ⁻¹' U) φ) : IsTest U fun x => φ (K⁻¹ • x) := by
  let e : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero K⁻¹ (inv_ne_zero hK)
  refine ⟨hφ.contDiff.comp (contDiff_id.const_smul K⁻¹), hφ.compact.comp_homeomorph e,
    fun x hx => ?_⟩
  have h1 := hφ.support (tsupport_comp_subset_preimage φ e.continuous hx)
  have h2 : K • K⁻¹ • x ∈ U := h1
  rwa [smul_inv_smul₀ hK] at h2

private theorem smul_preimage {U : Set Plane} {K : ℝ} (hK : K ≠ 0) :
    K • ((fun y : Plane => K • y) ⁻¹' U) = U := by
  rw [← image_smul]
  exact image_preimage_eq U fun x => ⟨K⁻¹ • x, smul_inv_smul₀ hK x⟩

private theorem setIntegral_comp {U : Set Plane} {K : ℝ} (hK : 0 < K) (f : Plane → ℝ) :
    ∫ y in (fun y : Plane => K • y) ⁻¹' U, f (K • y) = (K ^ 2)⁻¹ * ∫ x in U, f x := by
  rw [Measure.setIntegral_comp_smul_of_pos volume f _ hK, smul_preimage hK.ne',
    finrank_euclideanSpace_fin, smul_eq_mul]

/-- An eigenvalue of `U` gives the eigenvalue `K² l` of `K⁻¹U`. -/
theorem isDirichletEigenvalue_comp {U : Set Plane} {K l : ℝ} (hU : IsOpen U) (hK : 0 < K)
    (h : IsDirichletEigenvalue U l) :
    IsDirichletEigenvalue ((fun y : Plane => K • y) ⁻¹' U) (K ^ 2 * l) := by
  obtain ⟨u, p, hu, hne, heq⟩ := h
  have hK0 : K ≠ 0 := hK.ne'
  have hu' : IsH10 ((fun y : Plane => K • y) ⁻¹' U) (fun y => u (K • y))
      (fun y => K • p (K • y)) := by
    have h := hu.comp_similarity (LinearIsometryEquiv.refl ℝ Plane) 0 hK0
    simp only [zero_add] at h
    exact h
  refine ⟨_, _, hu', fun h0 => hne ?_, fun φ hφ => ?_⟩
  · have hq : Measure.QuasiMeasurePreserving (fun x : Plane => K⁻¹ • x) volume volume := by
      refine ⟨measurable_const_smul _, ?_⟩
      rw [Measure.map_addHaar_smul volume (inv_ne_zero hK0)]
      exact Measure.smul_absolutelyContinuous
    have h2 := hq.ae (ae_imp_of_ae_restrict h0)
    refine (ae_restrict_iff' hU.measurableSet).2 ?_
    filter_upwards [h2] with x hx hxU
    have := hx (show K • K⁻¹ • x ∈ U by rwa [smul_inv_smul₀ hK0])
    simpa only [smul_inv_smul₀ hK0, Pi.zero_apply] using this
  · have hψ := isTest_comp_inv hK0 hφ
    have hd : Differentiable ℝ φ := hφ.contDiff.differentiable (by simp)
    have hφψ : ∀ y, φ y = (fun x => φ (K⁻¹ • x)) (K • y) := fun y => by
      simp only [inv_smul_smul₀ hK0]
    have hg : ∀ y, ∇ φ y = K • ∇ (fun x => φ (K⁻¹ • x)) (K • y) := fun y => by
      rw [gradient_comp_smul hd, inv_smul_smul₀ hK0, smul_inv_smul₀ hK0]
    have e1 : ∀ y, ⟪K • p (K • y), ∇ φ y⟫ =
        K ^ 2 * ⟪p (K • y), ∇ (fun x => φ (K⁻¹ • x)) (K • y)⟫ := fun y => by
      rw [hg y, real_inner_smul_left, real_inner_smul_right]
      ring
    have e2 : ∀ y, u (K • y) * φ y = u (K • y) * φ (K⁻¹ • K • y) := fun y => by
      rw [inv_smul_smul₀ hK0]
    simp only [e1, e2]
    rw [integral_const_mul, setIntegral_comp hK (fun x => ⟪p x, ∇ (fun x => φ (K⁻¹ • x)) x⟫),
      setIntegral_comp hK (fun x => u x * φ (K⁻¹ • x)), heq _ hψ]
    field_simp

end DilateEigenvalue

open DilateEigenvalue in
/-- `b.h1`. The first eigenvalue of `K⁻¹U`, §4.6 and §13.3. -/
theorem Bg.DilateEigenvalue.proof : Bg.DilateEigenvalue.Stmt := by
  intro U K l hU hK h
  refine ⟨isDirichletEigenvalue_comp hU hK h.1, fun m hm => ?_⟩
  have h1 := isDirichletEigenvalue_comp (hU.preimage (continuous_const_smul K)) (inv_pos.2 hK) hm
  have e : (fun y : Plane => K⁻¹ • y) ⁻¹' ((fun y : Plane => K • y) ⁻¹' U) = U := by
    ext x
    simp only [mem_preimage, smul_inv_smul₀ hK.ne']
  rw [e] at h1
  have h2 := mul_le_mul_of_nonneg_left (h.2 _ h1) (sq_nonneg K)
  rwa [inv_pow, mul_inv_cancel_left₀ (pow_ne_zero 2 hK.ne')] at h2

end PlanarDrift
