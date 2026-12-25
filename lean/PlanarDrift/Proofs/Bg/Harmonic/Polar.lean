-- Adapted from an unpublished Lean project of S. Armstrong.
module

public import PlanarDrift.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod

/-! Polar coordinates in the plane around a point, for `Bg.CircleMean` (§11.3) and
`Bg.FourierCircle` (§8.5). -/

public section

open MeasureTheory Set
open scoped Real

namespace PlanarDrift.Harmonic

/-- The point of the unit circle at the angle `θ`. -/
@[expose] noncomputable def ang (θ : ℝ) : Plane := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- The derivative of `ang`. -/
@[expose] noncomputable def angD (θ : ℝ) : Plane := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

theorem norm_ang (θ : ℝ) : ‖ang θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [ang, Real.cos_sq_add_sin_sq]

theorem hasDerivAt_ang (θ : ℝ) : HasDerivAt ang (angD θ) θ := by
  have h : HasDerivAt (fun τ => ![Real.cos τ, Real.sin τ]) ![-Real.sin θ, Real.cos θ] θ := by
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact Real.hasDerivAt_cos θ
    · exact Real.hasDerivAt_sin θ
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap
    ).hasFDerivAt.comp_hasDerivAt θ h

theorem hasDerivAt_angD (θ : ℝ) : HasDerivAt angD (-ang θ) θ := by
  have h : HasDerivAt (fun τ => ![-Real.sin τ, Real.cos τ]) (-![Real.cos θ, Real.sin θ]) θ := by
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact (Real.hasDerivAt_sin θ).neg
    · exact Real.hasDerivAt_cos θ
  refine (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap
    ).hasFDerivAt.comp_hasDerivAt θ h).congr_deriv ?_
  rw [map_neg]; rfl

theorem continuous_ang : Continuous ang :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_ang θ).continuousAt

theorem continuous_angD : Continuous angD :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_angD θ).continuousAt

theorem ang_add_two_pi (θ : ℝ) : ang (θ + 2 * π) = ang θ := by simp [ang]

private theorem symm_polar (p : ℝ × ℝ) :
    Complex.orthonormalBasisOneI.repr (Complex.polarCoord.symm p) = p.1 • ang p.2 := by
  refine Complex.orthonormalBasisOneI.repr.symm.injective ?_
  rw [LinearIsometryEquiv.symm_apply_apply, Complex.polarCoord_symm_apply,
    ← Complex.orthonormalBasisOneI.sum_repr_symm, Fin.sum_univ_two]
  simp only [ang, Complex.coe_orthonormalBasisOneI, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.real_smul]
  push_cast
  ring

theorem exists_angle (x : Plane) : ∃ θ ∈ Ioc (-π) π, x = ‖x‖ • ang θ := by
  set z : ℂ := Complex.orthonormalBasisOneI.repr.symm x with hz
  have hn : ‖z‖ = ‖x‖ := LinearIsometryEquiv.norm_map _ _
  refine ⟨z.arg, ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩, ?_⟩
  have h := symm_polar (‖x‖, z.arg)
  rw [← h, Complex.polarCoord_symm_apply, ← hn]
  have := Complex.norm_mul_cos_add_sin_mul_I z
  simp only [Complex.ofReal_cos, Complex.ofReal_sin] at *
  rw [this, hz, LinearIsometryEquiv.apply_symm_apply]

/-- Integration in polar coordinates around `y`. -/
theorem integral_polar {f : Plane → ℝ} (hf : Integrable f) (y : Plane) :
    ∫ x, f x = ∫ r in Ioi (0 : ℝ), r * ∫ θ in (-π)..π, f (y + r • ang θ) := by
  set L := Complex.orthonormalBasisOneI.repr with hL
  have h1 : Integrable fun z : ℂ => f (y + L z) :=
    (L.measurePreserving.integrable_comp_emb L.toHomeomorph.measurableEmbedding).2
      (hf.comp_add_left y)
  have e1 : ∫ x, f x = ∫ z : ℂ, f (y + L z) := by
    rw [← integral_add_left_eq_self f y]
    exact (L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
      fun x => f (y + x)).symm
  have e2 := Complex.integral_comp_polarCoord_symm fun z => f (y + L z)
  have h2 : IntegrableOn (fun p : ℝ × ℝ => p.1 • f (y + p.1 • ang p.2))
      (Ioi 0 ×ˢ Ioo (-π) π) := by
    have h3 : Integrable fun p : ℝ × ℝ => f (y + L (Complex.measurableEquivRealProd.symm p)) :=
      (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding).2 h1
    have h4 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (s := polarCoord.target) (f := polarCoord.symm) polarCoord.open_target.measurableSet
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn
      (fun p : ℝ × ℝ => f (y + L (Complex.measurableEquivRealProd.symm p)))).1 h3.integrableOn
    refine h4.congr_fun (fun p hp => ?_) polarCoord.open_target.measurableSet
    have hp1 : 0 < p.1 := hp.1
    simp only [det_fderivPolarCoordSymm, abs_of_pos hp1,
      Complex.measurableEquivRealProd_symm_polarCoord_symm_apply, hL, symm_polar]
  rw [e1, ← e2, polarCoord_target]
  simp only [hL, symm_polar]
  rw [Measure.volume_eq_prod, setIntegral_prod _ h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [smul_eq_mul]
  rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo]

end PlanarDrift.Harmonic
