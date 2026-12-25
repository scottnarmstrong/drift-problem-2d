module

public import PlanarDrift.Statements.Bg.Layer
public import PlanarDrift.Proofs.Bg.LayerCutoff.Kernel
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! Target `Bg.LayerCutoff` (§13.3): a cutoff function for the layer of width `t` with a
universal constant, the convolution of the indicator of `{dist > t/2}` with the mollifier of radius
`t/8`. -/

public section

open MeasureTheory Set
open scoped Gradient Laplacian

namespace PlanarDrift

namespace LayerCutoff

/-- The derivatives of the mollifier of radius `h` have the sizes `1/h` and `1/h²` in `L¹`. -/
theorem integral_norm_fderiv_kernel {h : ℝ} (hh : 0 < h) :
    ∫ y, ‖fderiv ℝ (kernel h) y‖ = h⁻¹ * ∫ y, ‖fderiv ℝ unitKernel y‖ := by
  have e : ∀ y, ‖fderiv ℝ (kernel h) y‖ =
      h⁻¹ * ((h ^ 2)⁻¹ * ‖fderiv ℝ unitKernel (h⁻¹ • y)‖) := fun y => by
    have hd : Differentiable ℝ unitKernel := contDiff_unitKernel.differentiable (by simp)
    have h1 : HasFDerivAt (kernel h) ((h ^ 2)⁻¹ • (fderiv ℝ unitKernel (h⁻¹ • y)).comp
        (h⁻¹ • ContinuousLinearMap.id ℝ Plane)) y :=
      (((hd _).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul h⁻¹)).const_mul
        (h ^ 2)⁻¹)
    rw [h1.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul,
      norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (h ^ 2)⁻¹),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ h⁻¹)]
    ring
  simp only [e]
  rw [integral_const_mul, integral_scale hh fun z => ‖fderiv ℝ unitKernel z‖]

theorem dirD_scale {g : Plane → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a c : ℝ) (v : Plane) :
    dirD (fun y => a * g (c • y)) v = fun y => (a * c) * dirD g v (c • y) := by
  funext y
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have h1 : HasFDerivAt (fun y => a * g (c • y))
      (a • (fderiv ℝ g (c • y)).comp (c • ContinuousLinearMap.id ℝ Plane)) y :=
    ((hd _).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul c)).const_mul a
  unfold dirD
  rw [h1.fderiv]
  simp [mul_assoc]

theorem laplacian_kernel (h : ℝ) (y : Plane) :
    Δ (kernel h) y = (h⁻¹) ^ 2 * ((h ^ 2)⁻¹ * Δ unitKernel (h⁻¹ • y)) := by
  rw [laplacian_eq_sum_dirD (contDiff_kernel h), laplacian_eq_sum_dirD contDiff_unitKernel,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : kernel h = fun y => (h ^ 2)⁻¹ * unitKernel (h⁻¹ • y) := rfl
  rw [e, dirD_scale contDiff_unitKernel, dirD_scale (contDiff_dirD contDiff_unitKernel _)]
  ring

theorem integral_abs_laplacian_kernel {h : ℝ} (hh : 0 < h) :
    ∫ y, |Δ (kernel h) y| = (h⁻¹) ^ 2 * ∫ y, |Δ unitKernel y| := by
  have e : ∀ y, |Δ (kernel h) y| =
      (h⁻¹) ^ 2 * ((h ^ 2)⁻¹ * |Δ unitKernel (h⁻¹ • y)|) := fun y => by
    rw [laplacian_kernel, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (h⁻¹) ^ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (h ^ 2)⁻¹)]
  simp only [e]
  rw [integral_const_mul, integral_scale hh fun z => |Δ unitKernel z|]

/-- A convolution of a function bounded by one is bounded by the `L¹` norm of the kernel. -/
theorem abs_integral_mul_sub_le {f g : Plane → ℝ} (hf : ∀ t, |f t| ≤ 1) (hg : Integrable g)
    (x : Plane) : |∫ t, f t * g (x - t)| ≤ ∫ t, |g t| := by
  rw [← Real.norm_eq_abs, ← integral_sub_left_eq_self (fun t => |g t|) volume x]
  refine norm_integral_le_of_norm_le (hg.norm.comp_sub_left x) (.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf t)

end LayerCutoff

open LayerCutoff

theorem Bg.LayerCutoff.proof : Bg.LayerCutoff.Stmt := by
  set A := ∫ y, ‖fderiv ℝ unitKernel y‖ with hA
  set B := ∫ y, |Δ unitKernel y| with hB
  have hA0 : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ => abs_nonneg _
  refine ⟨8 * A + 64 * B + 1, by positivity, fun U hU hUb t ht => ?_⟩
  set h := t / 8 with hhdef
  have hh : 0 < h := by positivity
  set S : Set Plane := {x | t / 2 < Metric.infDist x Uᶜ} with hS
  have hSm : MeasurableSet S :=
    (isOpen_lt continuous_const (Metric.continuous_infDist_pt _)).measurableSet
  set f : Plane → ℝ := S.indicator fun _ => 1 with hf
  have hfl : LocallyIntegrable f := (locallyIntegrable_const (1 : ℝ)).indicator hSm
  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => by
    by_cases hx : x ∈ S <;> simp [hf, hx]
  have hf1 : ∀ x, |f x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hf01 x).1]; exact (hf01 x).2
  have hk := contDiff_kernel h
  have hkc := hasCompactSupport_kernel hh
  set χ := conv f (kernel h) with hχ
  have hχs : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_conv hfl hk hkc
  have hint : ∀ x, Integrable fun s => f (x - s) * kernel h s := fun x => by
    refine (integrable_kernel hh).bdd_mul (c := 1) ?_ (.of_forall fun s => hf1 _)
    exact ((measurable_const.indicator hSm).comp (by fun_prop)).aestronglyMeasurable
  have hsupp : Function.support χ ⊆ {x | 3 * t / 8 ≤ Metric.infDist x Uᶜ} := by
    intro x hx
    by_contra hcon
    apply hx
    rw [hχ, conv_apply_swap]
    refine integral_eq_zero_of_ae (.of_forall fun s => ?_)
    change f (x - s) * kernel h s = 0
    by_contra h0
    have h1 := norm_lt_of_kernel_ne_zero hh (right_ne_zero_of_mul h0)
    have h2 : x - s ∈ S := mem_of_indicator_ne_zero (left_ne_zero_of_mul h0)
    have h3 := Metric.infDist_le_infDist_add_dist (s := Uᶜ) (x := x - s) (y := x)
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg] at h3
    apply hcon
    change 3 * t / 8 ≤ Metric.infDist x Uᶜ
    have h4 : t / 2 < Metric.infDist (x - s) Uᶜ := h2
    linarith
  have hclosed : IsClosed {x : Plane | 3 * t / 8 ≤ Metric.infDist x Uᶜ} :=
    isClosed_le continuous_const (Metric.continuous_infDist_pt _)
  have hsubU : {x : Plane | 3 * t / 8 ≤ Metric.infDist x Uᶜ} ⊆ U := fun x hx => by
    by_contra hxU
    have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hxU
    rw [mem_ofPred_eq, h0] at hx
    linarith
  have htsupp : tsupport χ ⊆ {x | 3 * t / 8 ≤ Metric.infDist x Uᶜ} :=
    closure_minimal hsupp hclosed
  have htU : tsupport χ ⊆ U := htsupp.trans hsubU
  have hcomp : HasCompactSupport χ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport χ) (hUb.subset htU)
  refine ⟨χ, ⟨hχs, hcomp, htU⟩, fun x => ?_, fun x _ hx => ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [hχ, conv_apply_swap]
    refine ⟨integral_nonneg fun s => mul_nonneg (hf01 _).1 (kernel_nonneg _ _), ?_⟩
    rw [← integral_kernel hh]
    exact integral_mono (hint x) (integrable_kernel hh) fun s =>
      mul_le_of_le_one_left (kernel_nonneg _ _) (hf01 _).2
  · rw [hχ, conv_apply_swap, ← integral_kernel hh]
    refine integral_congr_ae (.of_forall fun s => ?_)
    change f (x - s) * kernel h s = kernel h s
    by_cases h0 : kernel h s = 0
    · rw [h0, mul_zero]
    have h1 := norm_lt_of_kernel_ne_zero hh h0
    have h3 := Metric.infDist_le_infDist_add_dist (s := Uᶜ) (x := x) (y := x - s)
    rw [dist_eq_norm, sub_sub_cancel] at h3
    have h2 : x - s ∈ S := by
      change t / 2 < Metric.infDist (x - s) Uᶜ
      linarith
    rw [hf, indicator_of_mem h2, one_mul]
  · rw [Basic.norm_gradient_eq]
    have key : ‖fderiv ℝ χ x‖ ≤ h⁻¹ * A := by
      rw [hA, ← integral_norm_fderiv_kernel hh]
      refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
        fun v => ?_
      have e : fderiv ℝ χ x v = ∫ s, f s * fderiv ℝ (kernel h) (x - s) v := by
        have := congrFun (dirD_conv hfl hk hkc v) x
        rw [conv_apply] at this
        exact this
      have hi : Integrable fun s => ‖fderiv ℝ (kernel h) s‖ :=
        ((hk.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hkc.fderiv ℝ)).norm
      rw [e, ← integral_mul_const,
        ← integral_sub_left_eq_self (fun s => ‖fderiv ℝ (kernel h) s‖ * ‖v‖) volume x]
      refine norm_integral_le_of_norm_le ((hi.mul_const ‖v‖).comp_sub_left x)
        (.of_forall fun s => ?_)
      rw [norm_mul, Real.norm_eq_abs (f s)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf1 s)).trans
        (ContinuousLinearMap.le_opNorm _ _)
    refine key.trans ?_
    have e : h⁻¹ * A = 8 * A / t := by rw [hhdef]; field_simp
    rw [e]
    gcongr
    linarith
  · have hi : Integrable (Δ (kernel h)) :=
      (Basic.continuous_laplacian hk).integrable_of_hasCompactSupport
        (hasCompactSupport_laplacian hk hkc)
    rw [hχ, laplacian_conv hfl hk hkc]
    refine (abs_integral_mul_sub_le hf1 hi x).trans ?_
    rw [integral_abs_laplacian_kernel hh, ← hB]
    have e : (h⁻¹) ^ 2 * B = 64 * B / t ^ 2 := by rw [hhdef]; field_simp; ring
    rw [e]
    gcongr
    linarith

end PlanarDrift
