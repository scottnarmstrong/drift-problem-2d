module

public import PlanarDrift.Defs.Small
public import PlanarDrift.Defs.Norms
public import PlanarDrift.Proofs.Bg.Kernels.YukawaConv
import PlanarDrift.Proofs.Bg.Basic.Gradient
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Basic.Vector

/-! Section 5, tools (§5.1): the convolution of a bounded field with the kernel `G_r` of
`(1-r²Δ)⁻¹`, its derivative, and the Hölder norm of a Lipschitz field. The residual and its linear
part are such convolutions. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.SmallA

/-- The convolution of a field with `G_r`. -/
noncomputable def vec (r : ℝ) (h : Plane → Plane) (x : Plane) : Plane :=
  ∫ y, smoothing r (x - y) • h y

theorem vec_def (r : ℝ) (h : Plane → Plane) (x : Plane) :
    vec r h x = ∫ y, smoothing r (x - y) • h y := by rw [vec]

theorem sqrt_inv_sq {r : ℝ} (hr : 0 < r) : √((r ^ 2)⁻¹) = r⁻¹ := by
  rw [Real.sqrt_inv, Real.sqrt_sq hr.le]

variable {r B : ℝ} {h : Plane → Plane}

theorem measurable_smoothing (r : ℝ) : Measurable (smoothing r) := by
  have h1 : Measurable fun p : Plane × ℝ => Real.exp (-((r ^ 2)⁻¹ * p.2)) * heat p.2 p.1 :=
    (by fun_prop : Measurable fun p : Plane × ℝ => Real.exp (-((r ^ 2)⁻¹ * p.2))).mul
      (Kernels.measurable_heat.comp measurable_swap)
  exact (h1.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioi 0))).measurable.const_mul _

theorem integrable_smoothing (hr : 0 < r) : Integrable (smoothing r) :=
  (Kernels.integrable_yukawa (by positivity)).const_mul _

theorem smoothing_nonneg (r : ℝ) (x : Plane) : 0 ≤ smoothing r x :=
  mul_nonneg (by positivity) (Kernels.yukawa_nonneg _ _)

theorem integral_smoothing (hr : 0 < r) : ∫ x, smoothing r x = 1 := by
  simp only [smoothing]
  rw [integral_const_mul, Kernels.integral_yukawa (by positivity)]
  field_simp

theorem integrable_vec (hr : 0 < r) (hm : AEStronglyMeasurable h volume) (hB : ∀ᵐ x, ‖h x‖ ≤ B)
    (x : Plane) : Integrable fun y => smoothing r (x - y) • h y :=
  ((Bg.ConvBounded.proof Plane _ h B (integrable_smoothing hr) hm hB).2 x).1

theorem norm_vec_le (hr : 0 < r) (hm : AEStronglyMeasurable h volume) (hB : ∀ᵐ x, ‖h x‖ ≤ B)
    (x : Plane) : ‖vec r h x‖ ≤ B := by
  have h1 := ((Bg.ConvBounded.proof Plane _ h B (integrable_smoothing hr) hm hB).2 x).2
  simp only [abs_of_nonneg (smoothing_nonneg r _), integral_smoothing hr, mul_one] at h1
  exact h1

theorem vec_apply (hr : 0 < r) (hm : AEStronglyMeasurable h volume) (hB : ∀ᵐ x, ‖h x‖ ≤ B)
    (x : Plane) (i : Fin 2) :
    vec r h x i = (r ^ 2)⁻¹ * ∫ y, yukawa (r ^ 2)⁻¹ (x - y) * h y i := by
  have h3 := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integral_comp_comm (integrable_vec hr hm hB x)
  rw [vec_def, ← integral_const_mul]
  refine h3.symm.trans (integral_congr_ae (.of_forall fun y => ?_))
  change smoothing r (x - y) * h y i = _
  simp only [smoothing]
  ring

theorem aesm_coord (hm : AEStronglyMeasurable h volume) (i : Fin 2) :
    AEStronglyMeasurable (fun y => h y i) volume :=
  (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hm

theorem contDiff_vec (hr : 0 < r) (hm : AEStronglyMeasurable h volume) (hB : ∀ᵐ x, ‖h x‖ ≤ B) :
    ContDiff ℝ 1 (vec r h) := by
  rw [contDiff_euclidean]
  intro i
  simp only [vec_apply hr hm hB]
  exact contDiff_const.mul (Bg.YukawaConv.proof _ (by positivity : 0 < (r ^ 2)⁻¹)
    |>.1 (fun y => h y i) _ B (aesm_coord hm i)
      (hB.mono fun y hy => (Hoelder.abs_apply_le_norm _ i).trans hy) fun _ => rfl).1

theorem integrable_gradient (hr : 0 < r) (hm : AEStronglyMeasurable h volume)
    (hB : ∀ᵐ x, ‖h x‖ ≤ B) (x : Plane) (i : Fin 2) :
    Integrable fun y => h y i • ∇ (yukawa (r ^ 2)⁻¹) (x - y) :=
  ((Kernels.integrable_gradient_yukawa (by positivity)).comp_sub_left x).bdd_smul B
    (aesm_coord hm i) (hB.mono fun y hy => (Hoelder.abs_apply_le_norm _ i).trans hy)

/-- The derivative of the convolution, times `r²`. -/
theorem fderiv_vec (hr : 0 < r) (hm : AEStronglyMeasurable h volume) (hB : ∀ᵐ x, ‖h x‖ ≤ B)
    (x v : Plane) (i : Fin 2) :
    r ^ 2 * fderiv ℝ (vec r h) x v i = ∫ y, h y i * ⟪∇ (yukawa (r ^ 2)⁻¹) (x - y), v⟫ := by
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  have h0 := (Bg.YukawaConv.proof _ hθ).1 (fun y => h y i)
    (fun x => ∫ y, yukawa (r ^ 2)⁻¹ (x - y) * h y i) B (aesm_coord hm i)
      (hB.mono fun y hy => (Hoelder.abs_apply_le_norm _ i).trans hy) fun _ => rfl
  rw [Basic.fderiv_apply_coord (contDiff_vec hr hm hB)]
  simp only [vec_apply hr hm hB]
  rw [fderiv_const_mul (h0.1.differentiable one_ne_zero x)]
  have h1 := inner_gradient_left (𝕜 := ℝ) (x := x) (y := v)
    (f := fun x => ∫ y, yukawa (r ^ 2)⁻¹ (x - y) * h y i)
  have h2 := (innerSL ℝ v).integral_comp_comm (integrable_gradient hr hm hB x i)
  rw [h0.2.2.1 x] at h1
  rw [smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (by positivity), ← h1,
    real_inner_comm]
  refine h2.symm.trans (integral_congr_ae (.of_forall fun y => ?_))
  simp only [innerSL_apply_apply, inner_smul_right, real_inner_comm]

theorem norm_fderiv_vec_le (hr : 0 < r) (hB0 : 0 ≤ B) (hm : AEStronglyMeasurable h volume)
    (hB : ∀ᵐ x, ‖h x‖ ≤ B) (x : Plane) : ‖fderiv ℝ (vec r h) x‖ ≤ 4 * B / r := by
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hK := (Kernels.integrable_gradient_yukawa hθ).norm.comp_sub_left x
  have hK1 := Kernels.integral_norm_gradient_yukawa_le hθ
  rw [sqrt_inv_sq hr, ← integral_sub_left_eq_self _ volume x] at hK1
  have h1 (i : Fin 2) : |fderiv ℝ (vec r h) x v i| ≤ 2 * B / r * ‖v‖ := by
    have h2 : |∫ y, h y i * ⟪∇ (yukawa (r ^ 2)⁻¹) (x - y), v⟫| ≤ 2 * r * B * ‖v‖ := by
      calc _ ≤ ∫ y, B * ‖v‖ * ‖∇ (yukawa (r ^ 2)⁻¹) (x - y)‖ := by
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le (hK.const_mul _) (hB.mono fun y hy => ?_)
            rw [norm_mul]
            calc _ ≤ B * (‖∇ (yukawa (r ^ 2)⁻¹) (x - y)‖ * ‖v‖) :=
                  mul_le_mul ((Hoelder.abs_apply_le_norm _ i).trans hy)
                      (norm_inner_le_norm (𝕜 := ℝ) _ _)
                    (norm_nonneg _) hB0
              _ = _ := by ring
        _ ≤ B * ‖v‖ * (Real.pi / 2 / r⁻¹) := by
            rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hK1 (by positivity)
        _ ≤ B * ‖v‖ * (2 * r) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_inv_eq_mul]
            exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) hr.le
        _ = _ := by ring
    rw [← fderiv_vec hr hm hB, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2)] at h2
    rw [← mul_le_mul_iff_right₀ (by positivity : 0 < r ^ 2)]
    refine h2.trans (le_of_eq ?_)
    field_simp
  refine (Basic.norm_le_two_mul h1).trans (le_of_eq ?_)
  ring

theorem norm_vec_sub_le (hr : 0 < r) (hB0 : 0 ≤ B) (hm : AEStronglyMeasurable h volume)
    (hB : ∀ᵐ x, ‖h x‖ ≤ B) (x y : Plane) : ‖vec r h x - vec r h y‖ ≤ 4 * B / r * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => (contDiff_vec hr hm hB).differentiable one_ne_zero z)
    (fun z _ => norm_fderiv_vec_le hr hB0 hm hB z) (mem_univ y) (mem_univ x)

/-! ### The Hölder norm -/

theorem norm_sub_le_of_mem {z x y : Plane} (hx : x ∈ openSquare z r) (hy : y ∈ openSquare z r) :
    ‖x - y‖ ≤ 2 * r := by
  refine Basic.norm_le_two_mul fun i => ?_
  have h1 := abs_lt.1 (hx i)
  have h2 := abs_lt.1 (hy i)
  rw [PiLp.sub_apply, abs_le]
  constructor <;> linarith

theorem holderNorm_le {f : Plane → Plane} {α M H : ℝ} {z : Plane} (hα : 0 < α) (hr : 0 < r)
    (hM0 : 0 ≤ M) (hH0 : 0 ≤ H) (hM : ∀ x ∈ openSquare z r, ‖f x‖ ≤ M)
    (hH : ∀ x ∈ openSquare z r, ∀ y ∈ openSquare z r, ‖f x - f y‖ ≤ H * (‖x - y‖ / r) ^ α) :
    holderNorm α z r f ≤ ENNReal.ofReal (M + H) := by
  have hrα := Real.rpow_pos_of_pos hr α
  rw [holderNorm, ENNReal.ofReal_add hM0 hH0]
  refine add_le_add (iSup₂_le fun x hx => ?_) ?_
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM x hx)
  have h1 : (⨆ x ∈ openSquare z r, ⨆ y ∈ openSquare z r, ‖f x - f y‖ₑ / ‖x - y‖ₑ ^ α) ≤
      ENNReal.ofReal (H / r ^ α) := by
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hH x hx y hy).trans (le_of_eq ?_))
    rw [Real.div_rpow (norm_nonneg _) hr.le]
    ring
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hrα.le, mul_div_cancel₀ _ hrα.ne']

end PlanarDrift.SmallA
