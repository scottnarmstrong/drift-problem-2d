module

public import PlanarDrift.Proofs.Flow.FreeSum.Moment
public import PlanarDrift.Proofs.Flow.Bonds.Young

/-! Convolutions with an even integrable kernel in `L²(ℝ²)`, for `Flow.FreeProduct.Stmt`
((7.38), §7.10): the kernel moves from one factor of an integral to the other, and the
product of two convolutions with `κ` is a form with the kernel `κ * κ`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FreeProduct

open FreeSum

variable {κ f g : Plane → ℝ}

/-- Young's inequality: the convolution of a function in `L¹` with one in `L²`. -/
theorem memLp_conv (hm : Measurable κ) (hκ : Integrable κ) (hf : Integrable f)
    (hf2 : MemLp f 2 volume) : MemLp (conv κ f) 2 volume := by
  change eLpNorm _ 2 volume < ∞
  obtain ⟨g, hg, hfg⟩ : ∃ g : Plane → ℝ≥0∞, Measurable g ∧ (fun x => ‖f x‖ₑ) =ᵐ[volume] g :=
    ⟨_, hf.aestronglyMeasurable.enorm.measurable_mk, hf.aestronglyMeasurable.enorm.ae_eq_mk⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
    (integrable_conv hκ hf).aestronglyMeasurable]
  have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
    hf.aestronglyMeasurable).1 hf2.eLpNorm_lt_top
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h2 ⊢
  have h3 : ∀ x, ‖conv κ f x‖ₑ ≤ ∫⁻ y, ‖κ (x - y)‖ₑ * g y := fun x => by
    refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr_ae ?_)
    filter_upwards [hfg] with y hy
    rw [enorm_mul, hy]
  refine (lintegral_mono fun x => pow_le_pow_left' (h3 x) 2).trans_lt ?_
  refine (FlowBonds.lintegral_young_sq hm.enorm hg).trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.pow_lt_top hκ.hasFiniteIntegral
  · refine lt_of_eq_of_lt (lintegral_congr_ae ?_) h2
    filter_upwards [hfg] with y hy
    rw [hy]

/-- An even kernel moves from one factor to the other. -/
theorem integral_conv_mul (hm : Measurable κ) (hκ : Integrable κ) (he : ∀ z, κ (-z) = κ z)
    (hf : Integrable f) (hf2 : MemLp f 2 volume) (hg : Integrable g) (hg2 : MemLp g 2 volume) :
    ∫ x, conv κ f x * g x = ∫ x, f x * conv κ g x := by
  have h1 := integrable_pair hκ hg
  have h2 : Integrable (fun p : Plane × Plane => f p.1 * (κ (p.1 - p.2) * g p.2))
      (volume.prod volume) := by
    refine (integrable_prod_iff (hf.aestronglyMeasurable.comp_fst.mul
      h1.aestronglyMeasurable)).2 ⟨?_, ?_⟩
    · filter_upwards [h1.prod_right_ae] with x hx
      exact hx.const_mul (f x)
    · have h3 := hf2.norm.integrable_mul (memLp_conv hm.norm hκ.norm hg.norm hg2.norm)
      refine h3.congr (.of_forall fun x => ?_)
      simp only [Pi.mul_apply, conv, norm_mul]
      rw [integral_const_mul]
  have h4 : ∀ x, f x * conv κ g x = ∫ y, f x * (κ (x - y) * g y) := fun x =>
    (integral_const_mul _ _).symm
  simp only [h4]
  rw [integral_integral_swap h2]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [conv]
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [← he (x - y), neg_sub]
  ring

/-- The product of two convolutions with `κ` has the kernel `κ * κ`. -/
theorem integral_conv_mul_conv (hm : Measurable κ) (hκ : Integrable κ)
    (he : ∀ z, κ (-z) = κ z) (hf : Integrable f) (hf2 : MemLp f 2 volume) (hg : Integrable g)
    (hg2 : MemLp g 2 volume) :
    ∫ x, conv κ f x * conv κ g x = ∫ x, conv (conv κ κ) f x * g x := by
  rw [← integral_conv_mul hm hκ he (integrable_conv hκ hf) (memLp_conv hm hκ hf hf2) hg hg2]
  refine integral_congr_ae ?_
  filter_upwards [conv_conv hκ hκ hf hm] with x hx
  rw [hx]

/-- The integral of `(1+γG)f (1+γG)g`. -/
theorem integral_product (hm : Measurable κ) (hκ : Integrable κ)
    (he : ∀ z, κ (-z) = κ z) (hf : Integrable f) (hf2 : MemLp f 2 volume) (hg : Integrable g)
    (hg2 : MemLp g 2 volume) (γ : ℝ) :
    Integrable (fun x => (f x + γ * conv κ f x) * (g x + γ * conv κ g x)) ∧
    ∫ x, (f x + γ * conv κ f x) * (g x + γ * conv κ g x) =
      (∫ x, f x * g x) + 2 * γ * (∫ x, f x * conv κ g x) +
        γ ^ 2 * ∫ x, conv (conv κ κ) f x * g x := by
  have cf := memLp_conv hm hκ hf hf2
  have cg := memLp_conv hm hκ hg hg2
  have i1 : Integrable fun x => f x * g x := hf2.integrable_mul hg2
  have i2 : Integrable fun x => γ * (f x * conv κ g x) := (hf2.integrable_mul cg).const_mul γ
  have i3 : Integrable fun x => γ * (conv κ f x * g x) := (cf.integrable_mul hg2).const_mul γ
  have i4 : Integrable fun x => γ ^ 2 * (conv κ f x * conv κ g x) :=
    (cf.integrable_mul cg).const_mul _
  have e : (fun x => (f x + γ * conv κ f x) * (g x + γ * conv κ g x)) = fun x =>
      f x * g x + γ * (f x * conv κ g x) + γ * (conv κ f x * g x) +
        γ ^ 2 * (conv κ f x * conv κ g x) := by
    funext x; ring
  have i12 : Integrable fun x => f x * g x + γ * (f x * conv κ g x) := i1.add i2
  have i123 : Integrable fun x => f x * g x + γ * (f x * conv κ g x) +
    γ * (conv κ f x * g x) := i12.add i3
  rw [e]
  refine ⟨i123.add i4, ?_⟩
  rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_conv_mul hm hκ he hf hf2 hg hg2,
    integral_conv_mul_conv hm hκ he hf hf2 hg hg2]
  ring

end PlanarDrift.FreeProduct
