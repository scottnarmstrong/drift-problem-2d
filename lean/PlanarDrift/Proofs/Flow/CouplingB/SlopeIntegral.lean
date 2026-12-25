module

public import PlanarDrift.Proofs.Bg.Kernels.YukawaMass
public import PlanarDrift.Proofs.Bg.Kernels.YukawaModulus
public import PlanarDrift.Proofs.Elliptic.Lines.Slices
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! (2.7) (§7.6) for the kernel `yukawa θ`: the integral over the plane of the
difference of `(∂_i G)²` at two values of `θ`. By the formula for the derivative in `θ`,
`∂_θ (∂_i G)² = x_i G ∂_i G`, and an integration by parts on the lines parallel to an axis reduces
the integral of this function to `-1/2 ∫ G² = -(8πθ)⁻¹`. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.CouplingB

open Kernels Lines

/-- The derivative in `θ` of `(∂_i G)²`. -/
@[expose] noncomputable def slopeRate (i : Fin 2) (θ : ℝ) (x : Plane) : ℝ :=
  x i * yukawa θ x * (∇ (yukawa θ) x) i

theorem hasDerivAt_slope_sq (i : Fin 2) {θ : ℝ} (hθ : 0 < θ) {x : Plane} (hx : x ≠ 0) :
    HasDerivAt (fun s => (∇ (yukawa s) x) i ^ 2) (slopeRate i θ x) θ := by
  have h := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_gradient_yukawa hθ hx)
  refine (h.pow 2).congr_deriv ?_
  simp [slopeRate]
  ring

theorem measurable_yukawa_uncurry : Measurable fun p : ℝ × Plane => yukawa p.1 p.2 := by
  have h : StronglyMeasurable fun p : (ℝ × Plane) × ℝ =>
      Real.exp (-(p.1.1 * p.2)) * heat p.2 p.1.2 := by
    refine Measurable.stronglyMeasurable (Measurable.mul (by fun_prop) ?_)
    exact measurable_heat.comp (measurable_snd.prodMk measurable_fst.snd)
  exact (h.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

theorem measurable_gradient_yukawa_uncurry :
    Measurable fun p : ℝ × Plane => ∫ t in Ioi (0 : ℝ), Real.exp (-(p.1 * t)) • ∇ (heat t) p.2 := by
  have h : StronglyMeasurable fun p : (ℝ × Plane) × ℝ =>
      Real.exp (-(p.1.1 * p.2)) • ∇ (heat p.2) p.1.2 := by
    refine Measurable.stronglyMeasurable (Measurable.smul
      (by fun_prop : Measurable fun p : (ℝ × Plane) × ℝ => Real.exp (-(p.1.1 * p.2))) ?_)
    exact measurable_gradient_heat.comp (measurable_snd.prodMk measurable_fst.snd)
  exact (h.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

/-- `|x| G |∇G| ≤ C G` and `|x| G ≤ C θ^{-1/2}`. -/
theorem exists_slopeRate_le : ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 2) (θ : ℝ) (x : Plane), 0 < θ → x ≠ 0 →
    |slopeRate i θ x| ≤ C * yukawa θ x ∧ ‖x‖ * yukawa θ x ≤ C / √θ := by
  obtain ⟨C, hC, h1⟩ := exists_iteratedFDeriv_yukawa_le le_rfl
  have hp := Real.pi_pos
  refine ⟨C + (4 * Real.pi)⁻¹ * 28 * 3, by positivity, fun i θ x hθ hx => ⟨?_, ?_⟩⟩
  · have h2 := h1 θ x hθ hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [pow_one, ← Basic.norm_gradient_eq_iteratedFDeriv] at h2
    have h3 : ‖∇ (yukawa θ) x‖ ≤ C / ‖x‖ := h2.trans
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by
        have := Real.sqrt_nonneg θ
        have : 0 ≤ √θ * ‖x‖ / 2 := by positivity
        linarith)))
    have hy := Kernels.yukawa_nonneg θ x
    rw [slopeRate, abs_mul, abs_mul, abs_of_nonneg hy]
    calc _ ≤ ‖x‖ * yukawa θ x * (C / ‖x‖) := by
          gcongr
          · exact PiLp.norm_apply_le x i
          · exact (PiLp.norm_apply_le _ i).trans h3
      _ = C * yukawa θ x := by field_simp
      _ ≤ _ := by gcongr; linarith [show 0 ≤ (4 * Real.pi)⁻¹ * 28 * 3 by positivity]
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hs : 0 < √θ := Real.sqrt_pos.2 hθ
    set r := √θ * ‖x‖ with hr
    have hr0 : 0 < r := by positivity
    have h2 : Real.posLog r⁻¹ ≤ r⁻¹ := by
      rw [Real.posLog]
      exact max_le (by positivity)
        ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
    have h3 : r * Real.exp (-(r / 2)) ≤ 2 := by
      have := Real.add_one_le_exp (r / 2)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have h4 : Real.exp (-(r / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [le_div_iff₀ hs]
    calc ‖x‖ * yukawa θ x * √θ = r * yukawa θ x := by rw [hr]; ring
      _ ≤ r * ((4 * Real.pi)⁻¹ * 28 * (1 + r⁻¹) * Real.exp (-(r / 2))) := by
          refine mul_le_mul_of_nonneg_left ((yukawa_le hθ hx).trans ?_) hr0.le
          gcongr
      _ = (4 * Real.pi)⁻¹ * 28 * (r * Real.exp (-(r / 2)) + Real.exp (-(r / 2))) := by
          field_simp
      _ ≤ (4 * Real.pi)⁻¹ * 28 * 3 := by gcongr; linarith
      _ ≤ _ := by linarith

/-- Integration by parts on lines, for a function which may be singular at one point. -/
theorem integral_eq_zero_of_slices (i : Fin 2) {f f' : Plane → ℝ} (hf : Integrable f)
    (hf' : Integrable f') (h : ∀ q : ℝ × ℝ, slice i q ≠ 0 →
      HasDerivAt (fun t => f (slice i (t, q.2))) (f' (slice i q)) q.1) : ∫ x, f' x = 0 := by
  have hm := measurePreserving_slice i
  have h1 : Integrable (fun q => f (slice i q)) (volume.prod volume) :=
    hm.integrable_comp_of_integrable hf
  have h2 : Integrable (fun q => f' (slice i q)) (volume.prod volume) :=
    hm.integrable_comp_of_integrable hf'
  have e : ∫ x, f' x = ∫ q, f' (slice i q) := by
    have := hf'.aestronglyMeasurable
    rw [← hm.map_eq] at this ⊢
    exact integral_map hm.aemeasurable this
  rw [e, Measure.volume_eq_prod, integral_prod_symm _ h2]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h1.prod_left_ae, h2.prod_left_ae, Measure.ae_ne volume (0 : ℝ)] with s a1 a2 hs
  refine integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun t => f (slice i (t, s))) (fun t => h (t, s) fun h0 => hs ?_) a2 a1
  have := congrArg (fun x : Plane => x (1 - i)) h0
  simpa [slice_ne (other_ne i)] using this

theorem hasDerivAt_slice (i : Fin 2) (q : ℝ × ℝ) :
    HasDerivAt (fun t => slice i (t, q.2)) (EuclideanSpace.single i (1 : ℝ)) q.1 := by
  have e : (fun t => slice i (t, q.2)) =
      fun t => slice i (0, q.2) + t • EuclideanSpace.single i (1 : ℝ) := by
    funext t
    ext d
    by_cases h : d = i <;> simp [slice, h]
  rw [e]
  simpa using ((hasDerivAt_id q.1).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
    (slice i (0, q.2))

theorem integrable_slopeRate (i : Fin 2) {θ : ℝ} (hθ : 0 < θ) : Integrable (slopeRate i θ) := by
  obtain ⟨C, hC, h1⟩ := exists_slopeRate_le
  have hm : Measurable (slopeRate i θ) :=
    ((PiLp.continuous_apply 2 _ i).measurable.mul (measurable_yukawa_uncurry.comp
      (measurable_const.prodMk measurable_id))).mul ((PiLp.continuous_apply 2 _ i).measurable.comp
      ((InnerProductSpace.toDual ℝ Plane).symm.continuous.measurable.comp (measurable_fderiv ℝ _)))
  refine ((integrable_yukawa hθ).const_mul C).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Kernels.ae_ne_zero] with x hx using (h1 i θ x hθ hx).1

theorem integral_slopeRate (i : Fin 2) {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, slopeRate i θ x = -(8 * Real.pi * θ)⁻¹ := by
  obtain ⟨C, hC, h1⟩ := exists_slopeRate_le
  have hsq : Integrable fun x => yukawa θ x ^ 2 :=
    (memLp_yukawa hθ (p := 2) (by norm_num) (by norm_num)).integrable_sq
  have hy : Measurable (yukawa θ) := measurable_yukawa_uncurry.comp
      (measurable_const.prodMk measurable_id)
  have hf : Integrable fun x : Plane => x i * yukawa θ x ^ 2 := by
    refine ((integrable_yukawa hθ).const_mul (C / √θ)).mono'
      ((PiLp.continuous_apply 2 _ i).measurable.mul (hy.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [Kernels.ae_ne_zero] with x hx
    have h2 := (h1 i θ x hθ hx).2
    have hy := Kernels.yukawa_nonneg θ x
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hy, pow_two, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ h2) hy
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) hy
  have hi := integrable_slopeRate i hθ
  have h := integral_eq_zero_of_slices i hf (hsq.add (hi.const_mul 2)) fun q hq => by
    have h3 := (differentiableAt_yukawa hθ hq).hasFDerivAt.comp_hasDerivAt q.1
      (hasDerivAt_slice i q)
    have h4 : HasDerivAt (fun t => slice i (t, q.2) i) 1 q.1 := by
      simp only [slice_self]
      exact hasDerivAt_id q.1
    refine (h4.mul (h3.pow 2)).congr_deriv ?_
    have h5 : fderiv ℝ (yukawa θ) (slice i q) (EuclideanSpace.single i 1) =
        (∇ (yukawa θ) (slice i q)) i := by
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
      simp
    change _ = yukawa θ (slice i q) ^ 2 + 2 * slopeRate i θ (slice i q)
    simp only [Pi.pow_apply, Function.comp_apply, h5, slopeRate]
    push_cast
    ring
  have h' : ∫ x, (yukawa θ x ^ 2 + 2 * slopeRate i θ x) = 0 := h
  rw [integral_add hsq (hi.const_mul 2), integral_const_mul, integral_yukawa_sq hθ] at h'
  have : (8 * Real.pi * θ)⁻¹ = (4 * Real.pi * θ)⁻¹ / 2 := by
    rw [show 8 * Real.pi * θ = 4 * Real.pi * θ * 2 by ring, mul_inv]; rfl
  linarith

theorem aestronglyMeasurable_slopeRate (i : Fin 2) {s : Set ℝ} (hs : MeasurableSet s)
    (h0 : ∀ θ ∈ s, 0 < θ) : AEStronglyMeasurable (Function.uncurry (slopeRate i))
      ((volume.restrict s).prod volume) := by
  have h : Measurable fun p : ℝ × Plane => p.2 i * yukawa p.1 p.2 *
      (∫ t in Ioi (0 : ℝ), Real.exp (-(p.1 * t)) • ∇ (heat t) p.2) i :=
    (((PiLp.continuous_apply 2 _ i).measurable.comp measurable_snd).mul
      measurable_yukawa_uncurry).mul
      ((PiLp.continuous_apply 2 _ i).measurable.comp measurable_gradient_yukawa_uncurry)
  refine h.aestronglyMeasurable.congr ?_
  have a1 : ∀ᵐ p ∂(volume.restrict s).prod (volume : Measure Plane), p.1 ∈ s :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hs)
  have a2 : ∀ᵐ p ∂(volume.restrict s).prod (volume : Measure Plane), p.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae Kernels.ae_ne_zero
  filter_upwards [a1, a2] with p h1 h2
  simp only [Function.uncurry, slopeRate]
  rw [(gradient_yukawa (h0 _ h1) h2).2]

/-- The integral over the plane of the difference of `(∂_i G)²` at `a` and at `b ≥ a`. -/
theorem integral_slope_sub (i : Fin 2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Integrable (fun x => (∇ (yukawa a) x) i ^ 2 - (∇ (yukawa b) x) i ^ 2) ∧
      ∫ x, ((∇ (yukawa a) x) i ^ 2 - (∇ (yukawa b) x) i ^ 2) =
        (8 * Real.pi)⁻¹ * Real.log (b / a) := by
  obtain ⟨C, hC, h1⟩ := exists_slopeRate_le
  have hpos : ∀ θ ∈ Ioc a b, 0 < θ := fun θ h => ha.trans h.1
  have hm := aestronglyMeasurable_slopeRate i measurableSet_Ioc hpos
  have hI : Integrable (Function.uncurry (slopeRate i))
      ((volume.restrict (Ioc a b)).prod volume) := by
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ h
      exact integrable_slopeRate i (hpos θ h)
    · refine Integrable.mono' (integrable_const (C * a⁻¹)) hm.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ h
      have hθ := hpos θ h
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc _ ≤ ∫ x, C * yukawa θ x := by
            refine integral_mono_ae (integrable_slopeRate i hθ).norm
              ((integrable_yukawa hθ).const_mul C) ?_
            filter_upwards [Kernels.ae_ne_zero] with x hx using (h1 i θ x hθ hx).1
        _ = C * θ⁻¹ := by rw [integral_const_mul, integral_yukawa hθ]
        _ ≤ _ := by gcongr; exact h.1.le
  have key : ∀ᵐ x : Plane, ∫ θ in Ioc a b, slopeRate i θ x =
      (∇ (yukawa b) x) i ^ 2 - (∇ (yukawa a) x) i ^ 2 := by
    filter_upwards [Kernels.ae_ne_zero, hI.prod_left_ae] with x hx h2
    rw [← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => (∇ (yukawa s) x) i ^ 2) (fun s hs => ?_) ?_
    · rw [uIcc_of_le hab] at hs
      exact hasDerivAt_slope_sq i (ha.trans_le hs.1) hx
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact h2
  have hJ : Integrable fun x => ∫ θ in Ioc a b, slopeRate i θ x := hI.integral_prod_right
  have e : (fun x => (∇ (yukawa a) x) i ^ 2 - (∇ (yukawa b) x) i ^ 2) =ᵐ[volume]
      fun x => -∫ θ in Ioc a b, slopeRate i θ x := by
    filter_upwards [key] with x hx
    rw [hx]; ring
  refine ⟨hJ.neg.congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_neg, ← integral_integral_swap hI,
    setIntegral_congr_fun measurableSet_Ioc
      (g := fun θ => -(8 * Real.pi)⁻¹ * θ⁻¹) (fun θ h => ?_)]
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le hab,
      integral_inv_of_pos ha (ha.trans_le hab)]
    ring
  · simp only [integral_slopeRate i (hpos θ h), mul_inv]; ring

end PlanarDrift.CouplingB
