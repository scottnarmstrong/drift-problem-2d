module

public import PlanarDrift.Proofs.Model.Gauge.Density
import PlanarDrift.Proofs.Bg.Basic.Gradient
import PlanarDrift.Proofs.Bg.Basic.Vector

/-! Proof of `Gauge.Residual.Stmt` (`x.model.gauge`, §3.1, §5.1, §6.1). The components of the
residual are `r⁻²` times the convolutions of `ηρbᵢ` with the kernel of `(r⁻²-Δ)⁻¹`, and the stream
function is `∂₁w₂ - ∂₂w₁` for these convolutions `wᵢ`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GaugeLemmas

open Spaces

variable {η r : ℝ} {b : Plane → Plane}

/-- The hypotheses on the density which are used: it is measurable and bounded. -/
theorem residual_apply (hY : Bg.YukawaBasic.Stmt) (hr : 0 < r) {C : ℝ}
    (hη : 0 ≤ η) (hρm : Measurable (density η b r)) (hρC : ∀ y, density η b r y ≤ C)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (x : Plane) (i : Fin 2) :
    residual η b r x i = (r ^ 2)⁻¹ * conv (r ^ 2)⁻¹ (cur η b r i) x := by
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  have h1 : Integrable fun y => smoothing r (x - y) :=
    ((hY _ hθ).2.2.1.comp_sub_left x).const_mul _
  have h2 : Integrable fun y => (smoothing r (x - y) * (η * density η b r y)) • b y := by
    have h3 : Integrable fun y => smoothing r (x - y) • ((η * density η b r y) • b y) := by
      refine h1.smul_bdd (η * C) ((hρm.const_mul η).smul hb).aestronglyMeasurable
        (.of_forall fun y => ?_)
      have := density_nonneg η b r y
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ η * density η b r y * 1 := by gcongr; exact hb1 y
        _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (hρC y) hη
    simpa only [smul_smul] using h3
  have h3 := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integral_comp_comm h2
  rw [residual, conv, ← integral_const_mul]
  refine h3.symm.trans (integral_congr_ae (.of_forall fun y => ?_))
  change smoothing r (x - y) * (η * density η b r y) * b y i = _
  simp only [smoothing, cur]
  ring

/-- The residual and the stream function through the convolutions. -/
theorem residual_facts (hY : Bg.YukawaBasic.Stmt) (hC : Bg.YukawaConv.Stmt) (hr : 0 < r) {C : ℝ}
    (hη : 0 ≤ η) (hρm : Measurable (density η b r)) (hρC : ∀ y, density η b r y ≤ C)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) :
    ContDiff ℝ 1 (residual η b r) ∧
    (∀ x v i, fderiv ℝ (residual η b r) x v i =
      (r ^ 2)⁻¹ * fderiv ℝ (conv (r ^ 2)⁻¹ (cur η b r i)) x v) ∧
    ∀ x, stream η b r x = ∇ (conv (r ^ 2)⁻¹ (cur η b r 1)) x 0 -
      ∇ (conv (r ^ 2)⁻¹ (cur η b r 0)) x 1 := by
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  have hra := residual_apply hY hr hη hρm hρC hb hb1
  have cw (i : Fin 2) : ContDiff ℝ 1 (conv (r ^ 2)⁻¹ (cur η b r i)) :=
    contDiff_conv hC hθ (measurable_cur hρm hb i).aestronglyMeasurable
      (.of_forall fun w => abs_cur_le hη hρC hb1 i w)
  have ce : ContDiff ℝ 1 (residual η b r) := by
    rw [contDiff_euclidean]
    intro i
    simp only [hra]
    exact contDiff_const.mul (cw i)
  have hd (x v : Plane) (i : Fin 2) : fderiv ℝ (residual η b r) x v i =
      (r ^ 2)⁻¹ * fderiv ℝ (conv (r ^ 2)⁻¹ (cur η b r i)) x v := by
    rw [Basic.fderiv_apply_coord ce]
    simp only [hra]
    rw [fderiv_const_mul ((cw i).differentiable one_ne_zero x)]
    rfl
  refine ⟨ce, hd, fun x => ?_⟩
  rw [stream, curl, hd, hd, gradient_apply, gradient_apply]
  field_simp

end GaugeLemmas

open GaugeLemmas in
theorem Gauge.Residual.proof_of (hK : Resolvent.Kernel.Stmt) : Gauge.Residual.Stmt := by
  have hY := Bg.YukawaBasic.proof
  have hC := Bg.YukawaConv.proof
  intro A
  obtain ⟨C, hC0, hρ⟩ := exists_density_le hK A
  refine ⟨Real.pi * C, fun η r b hη hr hA hb hb1 => ?_⟩
  obtain ⟨hρm, hρC⟩ := hρ η r b hη hr hA hb hb1
  obtain ⟨h1, h2, h3⟩ := residual_facts hY hC hr hη hρm hρC hb hb1
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  have hπ : 2 ≤ Real.pi := Real.two_le_pi
  have mw (i : Fin 2) := (measurable_cur hρm hb i).aestronglyMeasurable (μ := volume)
  have bw (i : Fin 2) : ∀ᵐ x, |cur η b r i x| ≤ η * C :=
    .of_forall fun w => abs_cur_le hη hρC hb1 i w
  have hs : √(r ^ 2)⁻¹ = r⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
  have hg (x : Plane) (i : Fin 2) : ‖∇ (conv (r ^ 2)⁻¹ (cur η b r i)) x‖ ≤
      η * C * (Real.pi / 2 * r) := by
    refine (norm_gradient_conv_le hC hθ (mw i) (bw i) x).trans_eq ?_
    rw [hs, div_inv_eq_mul]
  have cg (i j : Fin 2) : Continuous fun x => ∇ (conv (r ^ 2)⁻¹ (cur η b r i)) x j :=
    (by fun_prop : Continuous fun v : Plane => v j).comp
      (Basic.continuous_gradient (contDiff_conv hC hθ (mw i) (bw i)))
  refine ⟨h1, fun x => ⟨?_, ?_⟩, ?_, fun x => ?_, ?_⟩
  · refine (Basic.norm_le_two_mul (K := η * C) fun i => ?_).trans ?_
    · rw [residual_apply hY hr hη hρm hρC hb hb1, abs_mul, abs_of_pos hθ]
      refine (mul_le_mul_of_nonneg_left (abs_conv_le hC hθ (mw i) (bw i) x) hθ.le).trans_eq ?_
      field_simp
    · nlinarith [mul_nonneg hη hC0.le]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine (Basic.norm_le_two_mul (K := Real.pi * C * η / r / 2 * ‖v‖) fun i => ?_).trans_eq
        (by ring)
    rw [h2, abs_mul, abs_of_pos hθ]
    have h4 : ‖fderiv ℝ (conv (r ^ 2)⁻¹ (cur η b r i)) x‖ ≤ η * C * (Real.pi / 2 * r) := by
      have := hg x i
      rwa [gradient, LinearIsometryEquiv.norm_map] at this
    have h5 := ((fderiv ℝ (conv (r ^ 2)⁻¹ (cur η b r i)) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h4 (norm_nonneg v))
    refine (mul_le_mul_of_nonneg_left h5 hθ.le).trans_eq ?_
    field_simp
  · rw [show stream η b r = _ from funext h3]
    exact (cg 1 0).sub (cg 0 1)
  · rw [h3]
    have h4 := (PiLp.norm_apply_le (∇ (conv (r ^ 2)⁻¹ (cur η b r 1)) x) 0).trans (hg x 1)
    have h5 := (PiLp.norm_apply_le (∇ (conv (r ^ 2)⁻¹ (cur η b r 0)) x) 1).trans (hg x 0)
    refine (abs_sub _ _).trans ((add_le_add h4 h5).trans_eq ?_)
    ring
  · obtain ⟨p, hp⟩ := exists_isH1Loc_conv hC hθ (mw 1) (bw 1) 0
    obtain ⟨q, hq⟩ := exists_isH1Loc_conv hC hθ (mw 0) (bw 0) 1
    refine ⟨p - q, fun z l hz => ?_⟩
    rw [show stream η b r = _ from funext h3]
    exact (hp z l hz).sub (hq z l hz)

end PlanarDrift
