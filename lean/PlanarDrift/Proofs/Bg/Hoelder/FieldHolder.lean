module

public import PlanarDrift.Statements.Bg.Regularity
import PlanarDrift.Proofs.Bg.Hoelder.Pompeiu
import PlanarDrift.Proofs.Bg.Hoelder.RieszKernel
import Mathlib.Analysis.Real.Pi.Bounds

/-! Proof of `Bg.FieldHolder.Stmt` (node `b.riesz.holder`, §10.4). For the complex function
`f = F₁ - i F₂` one has `∂ₓ f + i ∂_y f = ∇·F - i curl F`, so the formula of Cauchy and Pompeiu
represents `F` by its divergence and curl; then Hölder's inequality. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace PlanarDrift

namespace Hoelder

/-- The isometry `x + i y ↦ (x, y)`. -/
private noncomputable def toPlane : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

private theorem toPlane_one : toPlane 1 = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [toPlane, Complex.orthonormalBasisOneI_repr_apply]

private theorem toPlane_I : toPlane Complex.I = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [toPlane, Complex.orthonormalBasisOneI_repr_apply]

/-- The complex function of a field. -/
private noncomputable def toComplex (F : Plane → Plane) (z : ℂ) : ℂ :=
  (F (toPlane z) 0 : ℂ) - Complex.I * (F (toPlane z) 1 : ℂ)

private theorem norm_toComplex_sub (F : Plane → Plane) (z w : ℂ) :
    ‖toComplex F z - toComplex F w‖ = ‖F (toPlane z) - F (toPlane w)‖ := by
  have e : toComplex F z - toComplex F w = ((F (toPlane z) 0 - F (toPlane w) 0 : ℝ) : ℂ) +
      ((-(F (toPlane z) 1 - F (toPlane w) 1) : ℝ) : ℂ) * Complex.I := by
    unfold toComplex; push_cast; ring
  rw [e, Complex.norm_add_mul_I, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, neg_sq]

private theorem hasFDerivAt_toComplex {F : Plane → Plane} (hF : ContDiff ℝ 1 F) (z v : ℂ) :
    fderiv ℝ (toComplex F) z v = (fderiv ℝ F (toPlane z) (toPlane v) 0 : ℂ) -
      Complex.I * (fderiv ℝ F (toPlane z) (toPlane v) 1 : ℂ) := by
  have h0 : HasFDerivAt (fun z => F (toPlane z))
      ((fderiv ℝ F (toPlane z)).comp (toPlane.toContinuousLinearEquiv : ℂ →L[ℝ] Plane)) z :=
    ((hF.differentiable one_ne_zero _).hasFDerivAt).comp z
      toPlane.toContinuousLinearEquiv.hasFDerivAt
  have h1 (i : Fin 2) := Complex.ofRealCLM.hasFDerivAt.comp z
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z h0)
  have h2 := (h1 0).sub ((h1 1).const_mul Complex.I)
  have h3 : HasFDerivAt (toComplex F) _ z := h2
  rw [h3.fderiv]
  simp

private theorem contDiff_toComplex {F : Plane → Plane} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (toComplex F) := by
  have h (i : Fin 2) : ContDiff ℝ 1 fun z : ℂ => (F (toPlane z) i : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (hF.comp toPlane.toContinuousLinearEquiv.contDiff))
  exact (h 0).sub (contDiff_const.mul (h 1))

/-- `∂ₓ f + i ∂_y f = ∇·F - i curl F`. -/
private theorem dbar_toComplex {F : Plane → Plane} (hF : ContDiff ℝ 1 F) (z : ℂ) :
    fderiv ℝ (toComplex F) z 1 + Complex.I * fderiv ℝ (toComplex F) z Complex.I =
      (divergence F (toPlane z) : ℂ) - Complex.I * (curl F (toPlane z) : ℂ) := by
  rw [hasFDerivAt_toComplex hF, hasFDerivAt_toComplex hF, toPlane_one, toPlane_I, divergence, curl]
  push_cast
  linear_combination -(fderiv ℝ F (toPlane z) (EuclideanSpace.single 1 1) 1 : ℂ) * Complex.I_mul_I

end Hoelder

open Hoelder

theorem Bg.FieldHolder.proof : Bg.FieldHolder.Stmt := by
  intro P hP
  have hP0 : 0 < P := by linarith
  obtain ⟨C, hC, hR⟩ := exists_integral_rieszBound_le hP
  refine ⟨2 * C, fun F hF hs x x' => ?_⟩
  set A := (eLpNorm (divergence F) (ENNReal.ofReal P) volume).toReal
  set B := (eLpNorm (curl F) (ENNReal.ofReal P) volume).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  obtain ⟨d, hd⟩ : ∃ d, d = ‖x - x'‖ := ⟨_, rfl⟩
  rw [← hd]
  rcases (hd ▸ norm_nonneg _ : 0 ≤ d).eq_or_lt with h0 | hd0
  · have : x = x' := sub_eq_zero.1 (norm_eq_zero.1 (hd ▸ h0.symm))
    rw [this, sub_self, norm_zero]; positivity
  -- divergence and curl
  have hDc (v : Plane) (i : Fin 2) : Continuous fun y => fderiv ℝ F y v i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hDs (v : Plane) (i : Fin 2) : HasCompactSupport fun y => fderiv ℝ F y v i :=
    (hs.fderiv ℝ).comp_left (g := fun L : Plane →L[ℝ] Plane => L v i) (by simp)
  have c1 : Continuous (divergence F) := (hDc _ 0).add (hDc _ 1)
  have c2 : Continuous (curl F) := (hDc _ 1).sub (hDc _ 0)
  have s1 : HasCompactSupport (divergence F) := (hDs _ 0).add (hDs _ 1)
  have s2 : HasCompactSupport (curl F) := (hDs _ 1).sub (hDs _ 0)
  have m1 : MemLp (divergence F) (ENNReal.ofReal P) volume := c1.memLp_of_hasCompactSupport s1
  have m2 : MemLp (curl F) (ENNReal.ofReal P) volume := c2.memLp_of_hasCompactSupport s2
  let D : Plane → ℝ := fun y => ‖divergence F y‖ + ‖curl F y‖
  have mD : MemLp D (ENNReal.ofReal P) volume := m1.norm.add m2.norm
  have hP1 : 1 ≤ ENNReal.ofReal P := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hDn : (eLpNorm D (ENNReal.ofReal P) volume).toReal ≤ A + B := by
    have h := eLpNorm_add_le (μ := volume) (f := fun y => ‖divergence F y‖)
      (g := fun y => ‖curl F y‖) hP1
    rw [eLpNorm_norm _ m1.aestronglyMeasurable, eLpNorm_norm _ m2.aestronglyMeasurable] at h
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨m1.ne, m2.ne⟩) h
    rwa [ENNReal.toReal_add m1.ne m2.ne] at h'
  have hD0 y : 0 ≤ D y := by positivity
  obtain ⟨i1, b1⟩ := hR D d x hd0 hD0 mD
  obtain ⟨i2, b2⟩ := hR D d x' hd0 hD0 mD
  -- the representation
  have hf := contDiff_toComplex hF
  have hfs : HasCompactSupport (toComplex F) := by
    have := (hs.comp_homeomorph toPlane.toHomeomorph)
    exact this.comp_left (g := fun a : Plane => (a 0 : ℂ) - Complex.I * (a 1 : ℂ)) (by simp)
  set g : ℂ → ℂ := fun z => fderiv ℝ (toComplex F) z 1 +
    Complex.I * fderiv ℝ (toComplex F) z Complex.I with hg
  have hgD z : ‖g z‖ ≤ D (toPlane z) := by
    rw [hg]
    simp only
    rw [dbar_toComplex hF]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
  have hfc := hf.continuous_fderiv one_ne_zero
  have hgc : Continuous g := (hfc.clm_apply continuous_const).add
    (continuous_const.mul (hfc.clm_apply continuous_const))
  have hgs : HasCompactSupport g :=
    (hfs.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L 1 + Complex.I * L Complex.I) (by simp)
  set w := toPlane.symm x with hw
  set w' := toPlane.symm x' with hw'
  have ew : toPlane w = x := toPlane.apply_symm_apply x
  have ew' : toPlane w' = x' := toPlane.apply_symm_apply x'
  have j1 := integrable_inv_mul_of_hasCompactSupport hgc hgs w
  have j2 := integrable_inv_mul_of_hasCompactSupport hgc hgs w'
  have hn (z a : ℂ) : ‖z - a‖ = ‖toPlane z - toPlane a‖ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  have hdw : ‖w - w'‖ = d := by rw [hn, ew, ew', hd]
  have rep : -(2 * π) * (toComplex F w - toComplex F w') =
      ∫ z, ((z - w)⁻¹ * g z - (z - w')⁻¹ * g z) := by
    rw [integral_sub j1 j2, pompeiu hf hfs, pompeiu hf hfs]; ring
  let G : Plane → ℝ := fun y => d * (rieszBound d ‖y - x‖ * D y + rieszBound d ‖y - x'‖ * D y)
  have iG : Integrable G := (i1.add i2).const_mul d
  have hmp : MeasurePreserving toPlane volume volume := toPlane.measurePreserving
  have bound : 2 * π * ‖F x - F x'‖ ≤ ∫ y, G y := by
    have e1 : 2 * π * ‖F x - F x'‖ = ‖-(2 * π) * (toComplex F w - toComplex F w')‖ := by
      rw [norm_mul, norm_toComplex_sub, ew, ew', norm_neg]
      congr 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      simp
    rw [e1, rep, ← hmp.integral_comp toPlane.toHomeomorph.measurableEmbedding G]
    refine norm_integral_le_of_norm_le
      (hmp.integrable_comp_of_integrable iG) ?_
    have hae : ∀ᵐ z : ℂ, z ∉ ({w, w'} : Set ℂ) :=
      (Set.toFinite ({w, w'} : Set ℂ)).countable.ae_notMem _
    filter_upwards [hae] with z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    have z1 : z - w ≠ 0 := sub_ne_zero.2 hz.1
    have z2 : z - w' ≠ 0 := sub_ne_zero.2 hz.2
    have e2 : (z - w)⁻¹ * g z - (z - w')⁻¹ * g z = (w - w') * ((z - w)⁻¹ * (z - w')⁻¹) * g z := by
      field_simp; ring
    rw [e2, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, hdw]
    have tri : d ≤ ‖z - w‖ + ‖z - w'‖ := by
      rw [← hdw, norm_sub_rev z w]
      have := norm_add_le (w - z) (z - w')
      rwa [sub_add_sub_cancel] at this
    have k := inv_mul_inv_le (norm_nonneg (z - w)) (norm_nonneg (z - w')) tri
    have k0 : 0 ≤ rieszBound d ‖z - w‖ + rieszBound d ‖z - w'‖ :=
      add_nonneg (rieszBound_nonneg (norm_nonneg _)) (rieszBound_nonneg (norm_nonneg _))
    calc _ ≤ d * (rieszBound d ‖z - w‖ + rieszBound d ‖z - w'‖) * D (toPlane z) := by
          gcongr
          exact hgD z
      _ = G (toPlane z) := by
          simp only [G]
          rw [hn z w, hn z w', ew, ew']; ring
  have hint : ∫ y, G y ≤ d * (2 * (C * d ^ (-(2 / P)) * (A + B))) := by
    simp only [G]
    rw [integral_const_mul, integral_add i1 i2]
    have k : C * d ^ (-(2 / P)) * (eLpNorm D (ENNReal.ofReal P) volume).toReal ≤
        C * d ^ (-(2 / P)) * (A + B) := by gcongr
    gcongr
    linarith
  have e4 : d ^ (1 - 2 / P) = d * d ^ (-(2 / P)) := by
    rw [sub_eq_add_neg, Real.rpow_add hd0, Real.rpow_one]
  have hpi : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
  calc ‖F x - F x'‖ ≤ 2 * π * ‖F x - F x'‖ := le_mul_of_one_le_left (norm_nonneg _) hpi
    _ ≤ _ := bound.trans hint
    _ = _ := by rw [e4]; ring

end PlanarDrift
