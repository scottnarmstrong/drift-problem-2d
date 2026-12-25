module

public import PlanarDrift.Defs.FlowSpace
public import PlanarDrift.Proofs.Flow.Bonds.Young
public import PlanarDrift.Proofs.Model.Resolvent.Base
public import PlanarDrift.Proofs.Bg.Kernels.ExpDecay
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! The convolution of `yukawa θ` with a function in `L²` which vanishes outside the square of side
three: it is in `H¹` of every square, and its gradient is the convolution with `∇ yukawa θ`
(`b.s7.massive`, §7.6). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient

namespace PlanarDrift.FlowBonds

/-- The convolution of `yukawa θ` with `u` near the point `a`. -/
@[expose] noncomputable def yconv (θ : ℝ) (u : Plane → ℝ) (a y : Plane) : ℝ :=
  ∫ y', yukawa θ (y + a - y') * u y'

/-- The convolution of the gradient of `yukawa θ` with `u` near the point `a`. -/
@[expose] noncomputable def yconvGrad (θ : ℝ) (u : Plane → ℝ) (a y : Plane) : Plane :=
  ∫ y', u y' • ∇ (yukawa θ) (y + a - y')

/-- Functions in `L²` which vanish outside the square of side three. -/
structure IsLocalFun (u : Plane → ℝ) : Prop where
  memLp : MemLp u 2 volume
  zero : ∀ x ∉ openSquare 0 3, u x = 0

variable {θ : ℝ} {u : Plane → ℝ}

theorem IsLocalFun.integrable (h : IsLocalFun u) : Integrable u := by
  have h1 : IntegrableOn u (openSquare 0 3) :=
    (h.memLp.restrict (openSquare 0 3)).integrable (by norm_num)
  exact h1.integrable_of_forall_notMem_eq_zero h.zero

theorem gradient_even {f : Plane → ℝ} (hf : ∀ x, f (-x) = f x) (x : Plane) :
    ∇ f (-x) = -∇ f x := by
  have h1 : (fun y => f (-y)) = f := funext hf
  have h2 : fderiv ℝ f x = -fderiv ℝ f (-x) := by
    have h3 := fderiv_comp_smul (𝕜 := ℝ) (f := f) (x := x) (-1)
    simp only [neg_smul, one_smul] at h3
    rwa [h1] at h3
  rw [gradient, gradient, h2, map_neg, neg_neg]

/-- Integration by parts for the kernel, which is even. -/
theorem integral_yukawa_partial (hθ : 0 < θ) {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ)
    (b : Plane) (i : Fin 2) :
    ∫ y, yukawa θ (y - b) * fderiv ℝ φ y (EuclideanSpace.single i 1) =
      -∫ y, (∇ (yukawa θ) (y - b)) i * φ y := by
  have hs := hφ.bddSmooth
  obtain ⟨M, hM⟩ := hφ.contDiff.continuous.bounded_above_of_compact_support hφ.compact
  have h1 := Kernels.pd_kconv hθ hs i b
  have e : ∀ f : Plane → ℝ, Kernels.kconv θ f = fun x => ∫ y, yukawa θ (x - y) * f y := by
    intro f; ext x
    rw [Kernels.kconv, ← integral_sub_left_eq_self _ volume x]
    simp
  have h2 := Kernels.gradient_yukawa_conv hθ hφ.contDiff.continuous.aestronglyMeasurable
    (.of_forall hM) b
  have hi : Integrable fun y => φ y • ∇ (yukawa θ) (b - y) :=
    ((Kernels.integrable_gradient_yukawa hθ).comp_sub_left b).bdd_smul M
      hφ.contDiff.continuous.aestronglyMeasurable (.of_forall hM)
  have h3 : ∀ f : Plane → ℝ, Kernels.pd i f b = (∇ f b) i := fun f => by
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single i (1 : ℝ))
      (y := fderiv ℝ f b)
    rw [Kernels.pd, ← this, EuclideanSpace.inner_single_right]
    simp [gradient]
  rw [h3, e, e, h2] at h1
  have h4 : (∫ y, φ y • ∇ (yukawa θ) (b - y)) i = ∫ y, φ y * (∇ (yukawa θ) (b - y)) i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi).symm
  rw [h4] at h1
  rw [← integral_neg]
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [Kernels.pd]
    rw [← Kernels.yukawa_neg θ (b - y), neg_sub]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    simp only
    rw [← neg_sub y b, gradient_even (Kernels.yukawa_neg θ)]
    simp [mul_comm]

theorem integrable_prod_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : Plane → E} (hk : Integrable k) (hu : Integrable u) (a : Plane) :
    Integrable (fun p : Plane × Plane => u p.2 • k (p.1 + a - p.2)) (volume.prod volume) := by
  have h := hu.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) (hk.comp_add_right a)
  refine h.congr (.of_forall fun p => ?_)
  simp only [ContinuousLinearMap.lsmul_apply]
  congr 2; abel

/-- A crude bound of the kernel and of its gradient. -/
theorem exists_crude (hθ : 0 < θ) : ∃ α : ℝ, 0 ≤ α ∧ ∀ z : Plane, z ≠ 0 →
    ‖yukawa θ z‖ ≤ α + α * ‖z‖⁻¹ ∧ ‖∇ (yukawa θ) z‖ ≤ α + α * ‖z‖⁻¹ := by
  obtain ⟨-, ⟨C, hC⟩, h3⟩ := Bg.YukawaDeriv.proof
  obtain ⟨C', hC'⟩ := h3 1 le_rfl
  have hp : ∀ z : Plane, Real.exp (-(√θ * ‖z‖ / 2)) ≤ 1 := fun z =>
    Real.exp_le_one_iff.2 (by rw [neg_nonpos]; positivity)
  have hs : 0 < √θ := Real.sqrt_pos.2 hθ
  refine ⟨|C| + |C| * (√θ)⁻¹ + |C'|, by positivity, fun z hz => ?_⟩
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h0 : 0 ≤ ‖z‖⁻¹ := by positivity
  constructor
  · rw [Real.norm_of_nonneg (Kernels.yukawa_nonneg θ z)]
    have h4 : Real.posLog (√θ * ‖z‖)⁻¹ ≤ (√θ)⁻¹ * ‖z‖⁻¹ := by
      rw [← mul_inv, Real.posLog_def]
      have h5 : 0 < (√θ * ‖z‖)⁻¹ := by positivity
      exact max_le h5.le ((Real.log_le_sub_one_of_pos h5).trans (by linarith))
    have h5 : 0 ≤ Real.posLog (√θ * ‖z‖)⁻¹ := Real.posLog_nonneg
    calc _ ≤ C * (1 + Real.posLog (√θ * ‖z‖)⁻¹) * Real.exp (-(√θ * ‖z‖ / 2)) := hC θ z hθ hz
      _ ≤ |C| * (1 + Real.posLog (√θ * ‖z‖)⁻¹) * 1 := by
        gcongr
        · exact le_abs_self C
        · exact hp z
      _ ≤ |C| * (1 + (√θ)⁻¹ * ‖z‖⁻¹) := by rw [mul_one]; gcongr
      _ ≤ _ := by
        have h6 := abs_nonneg C
        have h7 := abs_nonneg C'
        have h8 : 0 ≤ |C| * (√θ)⁻¹ := by positivity
        nlinarith [mul_nonneg h6 h0, mul_nonneg h7 h0]
  · rw [Basic.norm_gradient_eq_iteratedFDeriv]
    calc _ ≤ C' / ‖z‖ ^ 1 * Real.exp (-(√θ * ‖z‖ / 2)) := hC' θ z hθ hz
      _ ≤ |C'| / ‖z‖ ^ 1 * 1 := by
        gcongr
        · exact le_abs_self C'
        · exact hp z
      _ ≤ _ := by
        rw [pow_one, mul_one, div_eq_mul_inv]
        have h6 := abs_nonneg C
        have h7 := abs_nonneg C'
        have h8 : 0 ≤ |C| * (√θ)⁻¹ := by positivity
        nlinarith [mul_nonneg h6 h0, mul_nonneg h8 h0]

theorem aestronglyMeasurable_yconv (hθ : 0 < θ) (hu : Integrable u) (a : Plane) :
    AEStronglyMeasurable (yconv θ u a) volume := by
  refine (integrable_prod_kernel (Kernels.integrable_yukawa hθ) hu a).integral_prod_left
    |>.aestronglyMeasurable.congr (.of_forall fun y => ?_)
  simp only [yconv, smul_eq_mul, mul_comm]

theorem aestronglyMeasurable_yconvGrad (hθ : 0 < θ) (hu : Integrable u) (a : Plane) :
    AEStronglyMeasurable (yconvGrad θ u a) volume :=
  (integrable_prod_kernel (Kernels.integrable_gradient_yukawa hθ) hu a).integral_prod_left
    |>.aestronglyMeasurable

theorem isH1_yconv (hθ : 0 < θ) (hu : IsLocalFun u) (a : Plane) {l : ℝ} (hl : 1 ≤ l) :
    IsH1 (openSquare 0 l) (yconv θ u a) (yconvGrad θ u a) := by
  have hi := hu.integrable
  obtain ⟨α, hα, hb⟩ := exists_crude hθ
  obtain ⟨c, -, hc⟩ := exists_conv_le
  have m1 := aestronglyMeasurable_yconv hθ hi a
  have m2 := aestronglyMeasurable_yconvGrad hθ hi a
  refine ⟨?_, ?_, fun φ hφ i => ?_⟩
  · refine (hc ℝ (yukawa θ) u a l α α hl hα hα hu.memLp.aestronglyMeasurable hu.zero
      (fun z _ hz => (hb z hz).1) _ m1.restrict (.of_forall fun y => ?_)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.memLp)
    simp only [yconv, smul_eq_mul, mul_comm]
  · exact (hc Plane (∇ (yukawa θ)) u a l α α hl hα hα hu.memLp.aestronglyMeasurable hu.zero
      (fun z _ hz => (hb z hz).2) _ m2.restrict (.of_forall fun y => rfl)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.memLp)
  · have e1 : ∀ g : Plane → ℝ, (∀ x ∉ tsupport φ, g x = 0) →
        ∫ x in openSquare 0 l, g x = ∫ x, g x := fun g hg =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        hg x fun h => hx (hφ.support h)
    rw [e1 _ fun x hx => by rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]; simp,
      e1 _ fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]]
    set D : Plane → ℝ := fun y => fderiv ℝ φ y (EuclideanSpace.single i 1) with hD
    have hDc : Continuous D := LocalSpace.continuous_partial hφ i
    obtain ⟨M, hM⟩ := hDc.bounded_above_of_compact_support
      (LocalSpace.hasCompactSupport_partial hφ i)
    obtain ⟨M', hM'⟩ := hφ.contDiff.continuous.bounded_above_of_compact_support hφ.compact
    have i1 : Integrable (fun p : Plane × Plane => D p.1 * (u p.2 * yukawa θ (p.1 + a - p.2)))
        (volume.prod volume) :=
      (integrable_prod_kernel (Kernels.integrable_yukawa hθ) hi a).bdd_mul
        (hDc.comp continuous_fst).aestronglyMeasurable (c := M) (.of_forall fun p => hM _)
    have i2 := integrable_prod_kernel (Kernels.integrable_gradient_yukawa hθ) hi a
    have i3 : Integrable (fun p : Plane × Plane =>
        φ p.1 * (u p.2 * (∇ (yukawa θ) (p.1 + a - p.2)) i)) (volume.prod volume) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp i2).bdd_mul
        (hφ.contDiff.continuous.comp continuous_fst).aestronglyMeasurable (c := M')
        (.of_forall fun p => hM' _)
    calc ∫ y, yconv θ u a y * D y
        = ∫ y, ∫ y', D y * (u y' * yukawa θ (y + a - y')) := by
          refine integral_congr_ae (.of_forall fun y => ?_)
          simp only [yconv]
          rw [integral_const_mul, mul_comm]
          congr 2; ext y'; ring
      _ = ∫ y', ∫ y, D y * (u y' * yukawa θ (y + a - y')) := integral_integral_swap i1
      _ = ∫ y', ∫ y, -(φ y * (u y' * (∇ (yukawa θ) (y + a - y')) i)) := by
          refine integral_congr_ae (.of_forall fun y' => ?_)
          have h1 := integral_yukawa_partial hθ hφ (y' - a) i
          have h2 : ∀ y : Plane, y - (y' - a) = y + a - y' := fun y => by abel
          simp only [h2] at h1
          simp only
          calc _ = u y' * ∫ y, yukawa θ (y + a - y') * D y := by
                rw [← integral_const_mul]; congr 1; ext y; ring
            _ = _ := by
                rw [h1, ← integral_neg, ← integral_const_mul]; congr 1; ext y; ring
      _ = ∫ y, ∫ y', -(φ y * (u y' * (∇ (yukawa θ) (y + a - y')) i)) :=
          (integral_integral_swap i3.neg).symm
      _ = -∫ y, (yconvGrad θ u a y) i * φ y := by
          rw [← integral_neg]
          refine integral_congr_ae ?_
          filter_upwards [i2.prod_right_ae] with y hy
          have h1 : (yconvGrad θ u a y) i = ∫ y', u y' * (∇ (yukawa θ) (y + a - y')) i :=
            ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hy).symm
          rw [h1, integral_neg, integral_const_mul, mul_comm]

end PlanarDrift.FlowBonds
