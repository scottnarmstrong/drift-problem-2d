module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The formula of Cauchy and Pompeiu for a function `f : ℂ → ℂ` of class `C¹` with compact support:
`∫ (z - w)⁻¹ (∂ₓ f + i ∂_y f)(z) dz = -2π f(w)`. In real terms it represents a field in the plane by
its divergence and curl with the kernel of Riesz. Tool for `Bg.FieldHolder` (§10.4).

Proof: in polar coordinates around `w`, `∂ₓ + i ∂_y = e^{iθ} (∂_r + i r⁻¹ ∂_θ)`. -/

public section

open MeasureTheory Set Filter Topology
open scoped Real

namespace PlanarDrift.Hoelder

/-- `|z|⁻¹` is integrable in disks. -/
theorem integrable_inv_mul_of_hasCompactSupport {g : ℂ → ℂ} (hg : Continuous g)
    (hs : HasCompactSupport g) (w : ℂ) : Integrable fun z => (z - w)⁻¹ * g z := by
  suffices h : ∀ g : ℂ → ℂ, Continuous g → HasCompactSupport g →
      Integrable fun z => z⁻¹ * g z by
    have h1 := (h (fun z => g (z + w)) (by fun_prop)
      (hs.comp_homeomorph (Homeomorph.addRight w))).comp_sub_right w
    simpa using h1
  intro g hg hs
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hg
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  have h1 : Integrable fun z : ℂ => (Iic R).indicator (fun r : ℝ => r⁻¹) ‖z‖ := by
    rw [integrable_fun_norm_addHaar volume (f := (Iic R).indicator fun r : ℝ => r⁻¹)]
    have : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 R) := by simp
    have h2 : IntegrableOn ((Iic R).indicator fun _ : ℝ => (1 : ℝ)) (Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
      exact this
    refine h2.congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
    by_cases h : r ∈ Iic R
    · simp [indicator_of_mem h, Complex.finrank_real_complex, hr.ne']
    · simp [indicator_of_notMem h]
  refine (h1.const_mul C).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [norm_mul, norm_inv]
  by_cases hz : z ∈ tsupport g
  · have h2 : ‖z‖ ∈ Iic R := by simpa using hR hz
    rw [indicator_of_mem h2, mul_comm]
    gcongr
    exact hC z
  · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero, mul_zero]
    have : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    refine mul_nonneg this ?_
    rw [indicator_apply]
    split_ifs <;> positivity

/-- The unit vector with the angle `θ`. -/
private noncomputable def unitVec (θ : ℝ) : ℂ := Real.cos θ + Real.sin θ * Complex.I

private theorem norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  rw [unitVec, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I,
    Complex.norm_exp_ofReal_mul_I]

private theorem continuous_unitVec : Continuous unitVec := by unfold unitVec; fun_prop

private theorem hasDerivAt_unitVec (θ : ℝ) : HasDerivAt unitVec (Complex.I * unitVec θ) θ := by
  have h1 := (Real.hasDerivAt_cos θ).ofReal_comp
  have h2 := ((Real.hasDerivAt_sin θ).ofReal_comp).mul_const Complex.I
  refine (h1.add h2).congr_deriv ?_
  rw [unitVec]
  push_cast
  linear_combination -(Complex.sin θ) * Complex.I_mul_I

private theorem pompeiu_zero {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ∫ z : ℂ, z⁻¹ * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) = -(2 * π) * f 0 := by
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hDs : HasCompactSupport (fderiv ℝ f) := hs.fderiv ℝ
  obtain ⟨C, hC⟩ := hDs.exists_bound_of_continuous hD
  obtain ⟨R, hR⟩ := hDs.isCompact.isBounded.subset_closedBall 0
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  -- the two parts are integrable
  have hint (e : ℝ → ℂ) (he : Continuous e) (he1 : ∀ θ, ‖e θ‖ ≤ 1) :
      IntegrableOn (fun q : ℝ × ℝ => fderiv ℝ f (q.1 * unitVec q.2) (e q.2))
        (Ioi 0 ×ˢ Ioo (-π) π) (volume.prod volume) := by
    have hc : Continuous fun q : ℝ × ℝ => fderiv ℝ f (q.1 * unitVec q.2) (e q.2) :=
      (hD.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
        (continuous_unitVec.comp continuous_snd))).clm_apply (he.comp continuous_snd)
    have h1 : IntegrableOn (fun q : ℝ × ℝ => fderiv ℝ f (q.1 * unitVec q.2) (e q.2))
        (Icc 0 R ×ˢ Icc (-π) π) (volume.prod volume) :=
      hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine IntegrableOn.of_forall_sdiff_eq_zero h1 (measurableSet_Ioi.prod measurableSet_Ioo)
      fun q hq => ?_
    obtain ⟨⟨h2, h3⟩, h4⟩ := hq
    have h5 : ¬ q.1 ≤ R := fun h => h4 ⟨⟨le_of_lt h2, h⟩, h3.1.le, h3.2.le⟩
    have : fderiv ℝ f (q.1 * unitVec q.2) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => h5 ?_
      have := hR h
      rwa [mem_closedBall_zero_iff, norm_mul, norm_unitVec, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt h2)] at this
    rw [this]; rfl
  have i1 := hint unitVec continuous_unitVec fun θ => (norm_unitVec θ).le
  have i2 := hint (fun θ => Complex.I * unitVec θ) (continuous_const.mul continuous_unitVec)
    fun θ => by rw [norm_mul, norm_unitVec, Complex.norm_I, mul_one]
  -- the radial part
  have p1 : ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, fderiv ℝ f (q.1 * unitVec q.2) (unitVec q.2)
      ∂(volume.prod volume) = -(2 * π) * f 0 := by
    have h1 : ∀ θ, ∫ r in Ioi (0 : ℝ), fderiv ℝ f (r * unitVec θ) (unitVec θ) = -f 0 := by
      intro θ
      have hl : ContDiff ℝ 1 fun r : ℝ => (r : ℂ) * unitVec θ :=
        Complex.ofRealCLM.contDiff.mul contDiff_const
      have hcs : HasCompactSupport fun r : ℝ => f (r * unitVec θ) := by
        obtain ⟨S, hS⟩ := hs.isCompact.isBounded.subset_closedBall 0
        refine HasCompactSupport.intro (isCompact_Icc (a := -S) (b := S)) fun r hr => ?_
        refine image_eq_zero_of_notMem_tsupport fun h => hr ?_
        have := hS h
        rwa [mem_closedBall_zero_iff, norm_mul, norm_unitVec, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_le] at this
      have h2 := (HasCompactSupport.integral_Ioi_deriv_eq (hf.comp hl) hcs 0)
      have h3 (r : ℝ) : deriv (f ∘ fun r : ℝ => (r : ℂ) * unitVec θ) r =
          fderiv ℝ f (r * unitVec θ) (unitVec θ) := by
        have h4 : HasDerivAt (fun r : ℝ => (r : ℂ) * unitVec θ) (unitVec θ) r := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (unitVec θ)
        exact ((hdiff _).hasFDerivAt.comp_hasDerivAt r h4).deriv
      simp only [h3] at h2
      simpa using h2
    rw [← setIntegral_prod_swap, setIntegral_prod _ (by
      have := i1.swap
      exact this)]
    simp only [Prod.swap, h1, setIntegral_const]
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    rw [Complex.real_smul]; push_cast; ring
  -- the angular part
  have p2 : ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, fderiv ℝ f (q.1 * unitVec q.2)
      (Complex.I * unitVec q.2) ∂(volume.prod volume) = 0 := by
    rw [setIntegral_prod _ i2]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r (hr : 0 < r) => ?_
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h1 (θ : ℝ) : HasDerivAt (fun θ => (r : ℂ)⁻¹ * f (r * unitVec θ))
        (fderiv ℝ f (r * unitVec θ) (Complex.I * unitVec θ)) θ := by
      have h2 := ((hdiff _).hasFDerivAt.comp_hasDerivAt θ
        ((hasDerivAt_unitVec θ).const_mul (r : ℂ))).const_mul (r : ℂ)⁻¹
      refine h2.congr_deriv ?_
      have : (r : ℂ) * (Complex.I * unitVec θ) = r • (Complex.I * unitVec θ) :=
        (Complex.real_smul).symm
      rw [this, map_smul, Complex.real_smul, inv_mul_cancel_left₀ hr']
    have hc : Continuous fun θ => fderiv ℝ f (r * unitVec θ) (Complex.I * unitVec θ) :=
      (hD.comp (continuous_const.mul continuous_unitVec)).clm_apply
        (continuous_const.mul continuous_unitVec)
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h1 θ)
      (hc.intervalIntegrable (-π) π)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
      (by linarith [Real.pi_pos]), h3]
    simp [unitVec]
  rw [← Complex.integral_comp_polarCoord_symm]
  have e : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π, q.1 • ((Complex.polarCoord.symm q)⁻¹ *
      (fderiv ℝ f (Complex.polarCoord.symm q) 1 +
        Complex.I * fderiv ℝ f (Complex.polarCoord.symm q) Complex.I)) =
      fderiv ℝ f (q.1 * unitVec q.2) (unitVec q.2) +
        Complex.I * fderiv ℝ f (q.1 * unitVec q.2) (Complex.I * unitVec q.2) := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    have hr : 0 < r := hr
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hsymm : Complex.polarCoord.symm (r, θ) = r * unitVec θ :=
      Complex.polarCoord_symm_apply (r, θ)
    rw [hsymm]
    simp only
    set L := fderiv ℝ f (r * unitVec θ)
    have hu : unitVec θ * (Real.cos θ - Real.sin θ * Complex.I) = 1 := by
      have h : ((Real.cos θ : ℂ)) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      rw [unitVec]
      linear_combination h - (Real.sin θ : ℂ) ^ 2 * Complex.I_mul_I
    have hinv : (unitVec θ)⁻¹ = Real.cos θ - Real.sin θ * Complex.I :=
      (eq_inv_of_mul_eq_one_right hu).symm
    have e1 : L (unitVec θ) = Real.cos θ * L 1 + Real.sin θ * L Complex.I := by
      have : unitVec θ = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
        rw [unitVec, Complex.real_smul, Complex.real_smul, mul_one]
      rw [this, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    have e2 : L (Complex.I * unitVec θ) = -Real.sin θ * L 1 + Real.cos θ * L Complex.I := by
      have : Complex.I * unitVec θ = (-Real.sin θ) • (1 : ℂ) + Real.cos θ • Complex.I := by
        rw [unitVec, Complex.real_smul, Complex.real_smul, mul_one]
        push_cast
        linear_combination (Complex.sin θ) * Complex.I_mul_I
      rw [this, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
      push_cast; rfl
    rw [e1, e2, Complex.real_smul, mul_inv, hinv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hr',
      one_mul]
    linear_combination (-(Real.sin θ : ℂ) * L Complex.I) * Complex.I_mul_I
  rw [polarCoord_target, setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) e]
  have i2' := i2.const_mul Complex.I
  have := integral_add i1 i2'
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  rw [this, p1, integral_const_mul, p2, mul_zero, add_zero]

/-- The formula of Cauchy and Pompeiu. -/
theorem pompeiu {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (w : ℂ) :
    ∫ z : ℂ, (z - w)⁻¹ * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) =
      -(2 * π) * f w := by
  have h := pompeiu_zero (f := fun z => f (z + w)) (hf.comp (contDiff_id.add contDiff_const))
    (hs.comp_homeomorph (Homeomorph.addRight w))
  simp only [fderiv_comp_add_right, zero_add] at h
  rw [← h, ← integral_add_right_eq_self _ w]
  simp only [add_sub_cancel_right]

end PlanarDrift.Hoelder
