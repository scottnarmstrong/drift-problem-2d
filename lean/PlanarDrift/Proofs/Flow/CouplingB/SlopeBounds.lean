module

public import PlanarDrift.Proofs.Flow.CouplingB.CellSum
public import PlanarDrift.Proofs.Flow.CouplingB.SlopeIntegral
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! The difference of `(∂_i G)²` at two values of `θ` (§7.6): pointwise bounds, by
`Bg.YukawaDeriv` and `Bg.YukawaMass`, and the comparison of its sum over the points of `ℤ²` with
`|x| > 10ℓ` and its integral over the plane. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.CouplingB

open Kernels

/-- The difference of `(∂_i G)²` at `a` and at `b`. -/
@[expose] noncomputable def slopeDiff (i : Fin 2) (a b : ℝ) (x : Plane) : ℝ :=
  (∇ (yukawa a) x) i ^ 2 - (∇ (yukawa b) x) i ^ 2

/-- The majorant `|x|⁻¹ (1 + 2 (t|x|)^{-1/2}) e^{-t|x|/4}`. -/
@[expose] noncomputable def slopeMajorant (t : ℝ) (x : Plane) : ℝ :=
  ‖x‖⁻¹ * (1 + 2 / √(t * ‖x‖)) * Real.exp (-(t * ‖x‖ / 4))

theorem one_add_posLog_inv_le {r : ℝ} (hr : 0 < r) : 1 + Real.posLog r⁻¹ ≤ 1 + 2 / √r := by
  have h := Real.log_le_rpow_div (x := r⁻¹) (by positivity) (ε := 1 / 2) (by norm_num)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_inv] at h
  have h2 : (√r)⁻¹ / (1 / 2) = 2 / √r := by ring
  rw [h2] at h
  gcongr
  exact max_le (by positivity) h

theorem slopeMajorant_nonneg (t : ℝ) (x : Plane) : 0 ≤ slopeMajorant t x := by
  unfold slopeMajorant; positivity

theorem slopeMajorant_scale {t : ℝ} (ht : 0 < t) (x : Plane) :
    slopeMajorant t x = t * slopeMajorant 1 (t • x) := by
  unfold slopeMajorant
  rw [norm_smul, Real.norm_of_nonneg ht.le, one_mul, mul_inv]
  field_simp

theorem integrable_slopeMajorant_one : Integrable (slopeMajorant 1) := by
  have h1 := integrable_norm_rpow_mul_exp (a := 1) (c := 1 / 4) (by norm_num) (by norm_num)
  have h2 := (integrable_norm_rpow_mul_exp (a := 3 / 2) (c := 1 / 4) (by norm_num)
    (by norm_num)).const_mul 2
  refine (h1.add h2).congr ?_
  filter_upwards [Kernels.ae_ne_zero] with x hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e : ‖x‖ ^ (-(3 / 2) : ℝ) = ‖x‖⁻¹ * (√‖x‖)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]
    norm_num
  simp only [Pi.add_apply, slopeMajorant, e, Real.rpow_neg_one, one_mul]
  rw [show 1 / 4 * ‖x‖ = ‖x‖ / 4 by ring]
  ring

theorem integral_slopeMajorant {t : ℝ} (ht : 0 < t) : Integrable (slopeMajorant t) ∧
    ∫ x, slopeMajorant t x = (∫ x, slopeMajorant 1 x) / t := by
  have e : slopeMajorant t = fun x => t * slopeMajorant 1 (t • x) :=
    funext (slopeMajorant_scale ht)
  refine ⟨?_, ?_⟩
  · rw [e]
    exact ((integrable_comp_smul_iff volume _ ht.ne').2 integrable_slopeMajorant_one).const_mul t
  · rw [e, integral_const_mul, Measure.integral_comp_smul]
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    rw [abs_of_pos (by positivity)]
    field_simp

/-- The gradient of the kernel and its derivative at two values of `θ`, and their differences. -/
theorem slope_facts : ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ) (x : Plane), 0 < a → a ≤ b → x ≠ 0 →
    let e := Real.exp (-(√a * ‖x‖ / 2))
    let w := (1 + Real.posLog (√a * ‖x‖)⁻¹) * e
    ‖∇ (yukawa a) x‖ ≤ C / ‖x‖ * e ∧ ‖∇ (yukawa b) x‖ ≤ C / ‖x‖ * e ∧
      ‖fderiv ℝ (∇ (yukawa a)) x‖ ≤ C / ‖x‖ ^ 2 * e ∧
      ‖fderiv ℝ (∇ (yukawa b)) x‖ ≤ C / ‖x‖ ^ 2 * e ∧
      ‖∇ (yukawa a) x - ∇ (yukawa b) x‖ ≤ C * (b - a) * ‖x‖ * w ∧
      ‖fderiv ℝ (∇ (yukawa a)) x - fderiv ℝ (∇ (yukawa b)) x‖ ≤ C * (b - a) * w := by
  obtain ⟨C1, hC1, h1⟩ := exists_iteratedFDeriv_yukawa_le le_rfl
  obtain ⟨C2, hC2, h2⟩ := exists_iteratedFDeriv_yukawa_le one_le_two
  obtain ⟨C3, hC3, h3⟩ := exists_difference_one
  obtain ⟨C4, hC4, h4⟩ := exists_difference_two
  refine ⟨C1 + C2 + C3 + C4, by positivity, fun a b x ha hab hx => ?_⟩
  intro e w
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hb := ha.trans_le hab
  have hw0 : 0 ≤ w :=
    mul_nonneg (add_nonneg zero_le_one Real.posLog_nonneg) (Real.exp_pos _).le
  have hsub : 0 ≤ b - a := sub_nonneg.2 hab
  have hexp : ∀ θ, a ≤ θ → Real.exp (-(√θ * ‖x‖ / 2)) ≤ e := fun θ hθ =>
    Real.exp_le_exp.2 (by gcongr)
  have hg : ∀ θ, a ≤ θ → ‖∇ (yukawa θ) x‖ ≤ (C1 + C2 + C3 + C4) / ‖x‖ * e := fun θ hθ => by
    have h := h1 θ x (ha.trans_le hθ) hx
    rw [pow_one, ← Basic.norm_gradient_eq_iteratedFDeriv] at h
    refine h.trans (mul_le_mul ?_ (hexp θ hθ) (Real.exp_pos _).le (by positivity))
    gcongr; linarith
  have hh : ∀ θ, a ≤ θ → ‖fderiv ℝ (∇ (yukawa θ)) x‖ ≤ (C1 + C2 + C3 + C4) / ‖x‖ ^ 2 * e :=
    fun θ hθ => by
    have h := h2 θ x (ha.trans_le hθ) hx
    rw [← norm_fderiv_gradient] at h
    refine h.trans (mul_le_mul ?_ (hexp θ hθ) (Real.exp_pos _).le (by positivity))
    gcongr; linarith
  have eg : ∀ y, y ≠ 0 → ∇ (fun y => yukawa a y - yukawa b y) y =
      ∇ (yukawa a) y - ∇ (yukawa b) y := fun y hy => by
    unfold gradient
    rw [fderiv_fun_sub (differentiableAt_yukawa ha hy) (differentiableAt_yukawa hb hy), map_sub]
  refine ⟨hg a le_rfl, hg b hab, hh a le_rfl, hh b hab, ?_, ?_⟩
  · have h := h3 a b x ha hab hx
    rw [← Basic.norm_gradient_eq_iteratedFDeriv, eg x hx] at h
    calc _ ≤ _ := h
      _ = C3 * (b - a) * ‖x‖ * w := by simp only [w, e]; field_simp
      _ ≤ _ := by gcongr; linarith
  · have h := h4 a b x ha hab hx
    have e2 : fderiv ℝ (∇ (fun y => yukawa a y - yukawa b y)) x =
        fderiv ℝ (∇ (yukawa a)) x - fderiv ℝ (∇ (yukawa b)) x := by
      rw [← fderiv_fun_sub (differentiableAt_gradient_yukawa ha hx)
        (differentiableAt_gradient_yukawa hb hx)]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [isOpen_compl_zero.mem_nhds hx] with y hy using eg y hy
    rw [← norm_fderiv_gradient, e2] at h
    calc _ ≤ _ := h
      _ = C4 * (b - a) * w := by simp only [w, e]; field_simp
      _ ≤ _ := by gcongr; linarith

theorem exists_slopeDiff_le : ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 2) (a b : ℝ) (x : Plane), 0 < a →
    a ≤ b → x ≠ 0 → DifferentiableAt ℝ (slopeDiff i a b) x ∧
      |slopeDiff i a b x| ≤ C * (b - a) * ((1 + 2 / √(√a * ‖x‖)) *
        Real.exp (-(√a * ‖x‖ / 2))) ∧
      ‖fderiv ℝ (slopeDiff i a b) x‖ ≤ C * (b - a) * (‖x‖⁻¹ * (1 + 2 / √(√a * ‖x‖)) *
        Real.exp (-(√a * ‖x‖ / 2))) := by
  obtain ⟨C, hC, h⟩ := slope_facts
  refine ⟨4 * C ^ 2, by positivity, fun i a b x ha hab hx => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h a b x ha hab hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hsub : 0 ≤ b - a := sub_nonneg.2 hab
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  set w := (1 + 2 / √(√a * ‖x‖)) * Real.exp (-(√a * ‖x‖ / 2)) with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : (1 + Real.posLog (√a * ‖x‖)⁻¹) * Real.exp (-(√a * ‖x‖ / 2)) ≤ w :=
    mul_le_mul_of_nonneg_right (one_add_posLog_inv_le (by positivity)) (Real.exp_pos _).le
  have hexp : Real.exp (-(√a * ‖x‖ / 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  replace h1 := h1.trans (mul_le_of_le_one_right (by positivity) hexp)
  replace h2 := h2.trans (mul_le_of_le_one_right (by positivity) hexp)
  replace h3 := h3.trans (mul_le_of_le_one_right (by positivity) hexp)
  replace h5 := h5.trans (mul_le_mul_of_nonneg_left hw1 (by positivity))
  replace h6 := h6.trans (mul_le_mul_of_nonneg_left hw1 (by positivity))
  set L : Plane →L[ℝ] ℝ := EuclideanSpace.proj i with hL
  have hLn : ∀ v : Plane, |L v| ≤ ‖v‖ := fun v => PiLp.norm_apply_le v i
  have hLc : ∀ T : Plane →L[ℝ] Plane, ‖L.comp T‖ ≤ ‖T‖ := fun T =>
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => (hLn _).trans (T.le_opNorm v)
  set A := ∇ (yukawa a) x
  set B := ∇ (yukawa b) x
  set A' := fderiv ℝ (∇ (yukawa a)) x
  set B' := fderiv ℝ (∇ (yukawa b)) x
  have dA : HasFDerivAt (fun y => L (∇ (yukawa a) y)) (L.comp A') x :=
    L.hasFDerivAt.comp x (differentiableAt_gradient_yukawa ha hx).hasFDerivAt
  have dB : HasFDerivAt (fun y => L (∇ (yukawa b) y)) (L.comp B') x :=
    L.hasFDerivAt.comp x (differentiableAt_gradient_yukawa (ha.trans_le hab) hx).hasFDerivAt
  have dF : HasFDerivAt (slopeDiff i a b)
      ((2 * L A) • L.comp A' - (2 * L B) • L.comp B') x := by
    have := (dA.pow 2).sub (dB.pow 2)
    refine (HasFDerivAt.congr_fderiv this ?_)
    simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
    rfl
  refine ⟨dF.differentiableAt, ?_, ?_⟩
  · have e : slopeDiff i a b x = L (A - B) * (L A + L B) := by
      rw [map_sub]; change L A ^ 2 - L B ^ 2 = _; ring
    rw [e, abs_mul]
    calc _ ≤ (C * (b - a) * ‖x‖ * w) * (C / ‖x‖ + C / ‖x‖) := by
          gcongr
          · exact (hLn _).trans h5
          · exact (abs_add_le _ _).trans (add_le_add ((hLn _).trans h1) ((hLn _).trans h2))
      _ = 2 * C ^ 2 * (b - a) * w := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  · rw [dF.fderiv]
    have e : (2 * L A) • L.comp A' - (2 * L B) • L.comp B' =
        (2 * L (A - B)) • L.comp A' + (2 * L B) • L.comp (A' - B') := by
      ext v
      simp
      ring
    rw [e]
    calc _ ≤ |2 * L (A - B)| * ‖L.comp A'‖ + |2 * L B| * ‖L.comp (A' - B')‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2 * (C * (b - a) * ‖x‖ * w) * (C / ‖x‖ ^ 2) + 2 * (C / ‖x‖) * (C * (b - a) * w) := by
          rw [abs_mul, abs_mul, abs_two]
          gcongr
          · exact (hLn _).trans h5
          · exact (hLc _).trans h3
          · exact (hLn _).trans h2
          · exact (hLc _).trans h6
      _ = 4 * C ^ 2 * (b - a) * (‖x‖⁻¹ * w) := by field_simp; ring
      _ = _ := by rw [hw]; ring

/-- The sum over the points with `|x| > 10ℓ` and the integral. -/
theorem exists_sum_slopeDiff : ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 2) (a b : ℝ) (ℓ : ℕ), 0 < a → a ≤ b →
    1 ≤ ℓ → Summable ({x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
      fun x => slopeDiff i a b (latticePoint x)) ∧
    |∑' x, {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
        (fun x => slopeDiff i a b (latticePoint x)) x - (8 * Real.pi)⁻¹ * Real.log (b / a)| ≤
      C * ℓ * ((b - a) / √a) := by
  obtain ⟨C, hC, h⟩ := exists_slopeDiff_le
  have hI0 : 0 ≤ ∫ x, slopeMajorant 1 x :=
    integral_nonneg fun x => slopeMajorant_nonneg 1 x
  refine ⟨44 * C * (∫ x, slopeMajorant 1 x) + 1, by positivity, fun i a b ℓ ha hab hℓ => ?_⟩
  obtain ⟨i1, e1⟩ := integral_slope_sub i ha hab
  set t := √a with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 ha
  obtain ⟨i2, e2⟩ := integral_slopeMajorant ht0
  have hsub : 0 ≤ b - a := sub_nonneg.2 hab
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  set D := 4 * (11 * ℓ) * C * (b - a) with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨s1, s2⟩ := cell_compare
    (a := {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
      fun x => slopeDiff i a b (latticePoint x)) (F := slopeDiff i a b)
    (M := fun x => D * slopeMajorant t x) i1 (i2.const_mul D) (by
      filter_upwards [Kernels.ae_ne_zero] with y hy
      have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
      set p := latticePoint (nearest y) with hp
      have hpy : ‖p - y‖ ≤ 1 := norm_nearest_sub_le y
      set q := 1 + 2 / √(t * ‖y‖) with hq
      have hq1 : 1 ≤ q := by rw [hq]; linarith [show 0 ≤ 2 / √(t * ‖y‖) by positivity]
      by_cases hfar : 10 * (ℓ : ℝ) < ‖p‖
      · rw [indicator_of_mem (show nearest y ∈ {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}
          from hfar)]
        have hyn : 9 ≤ ‖y‖ := by linarith [norm_sub_norm_le p y]
        have hz : ∀ z ∈ segment ℝ y p, ‖y‖ / 2 ≤ ‖z‖ ∧ z ≠ 0 := by
          intro z hz
          have h1 : ‖z - y‖ ≤ 1 := by
            have h0 : segment ℝ y p ⊆ Metric.closedBall y 1 :=
              (convex_closedBall y 1).segment_subset (Metric.mem_closedBall_self zero_le_one)
                (by rwa [Metric.mem_closedBall, dist_eq_norm])
            simpa [dist_eq_norm] using h0 hz
          have h2 : ‖y‖ / 2 ≤ ‖z‖ := by
            have := norm_sub_norm_le y z
            rw [norm_sub_rev] at this
            linarith
          exact ⟨h2, norm_pos_iff.1 (by linarith)⟩
        have hb : ∀ z ∈ segment ℝ y p, ‖fderiv ℝ (slopeDiff i a b) z‖ ≤
            C * (b - a) * (4 * slopeMajorant t y) := by
          intro z hzs
          obtain ⟨z1, z2⟩ := hz z hzs
          refine (h i a b z ha hab z2).2.2.trans ?_
          have hz0 : 0 < ‖z‖ := norm_pos_iff.2 z2
          have k1 : ‖z‖⁻¹ ≤ 2 * ‖y‖⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hy0, inv_mul_le_iff₀ hz0]; linarith
          have k2 : 1 + 2 / √(t * ‖z‖) ≤ 2 * q := by
            have j1 : √(t * ‖y‖) ≤ 2 * √(t * ‖z‖) := by
              rw [← Real.sqrt_sq (zero_le_two (α := ℝ)), ← Real.sqrt_mul (by positivity)]
              refine Real.sqrt_le_sqrt ?_
              nlinarith
            have j2 : 2 / √(t * ‖z‖) ≤ 2 * (2 / √(t * ‖y‖)) := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              linarith
            rw [hq]; linarith
          have k3 : Real.exp (-(t * ‖z‖ / 2)) ≤ Real.exp (-(t * ‖y‖ / 4)) := by
            refine Real.exp_le_exp.2 ?_
            nlinarith
          calc _ ≤ C * (b - a) * (2 * ‖y‖⁻¹ * (2 * q) * Real.exp (-(t * ‖y‖ / 4))) := by gcongr
            _ = _ := by rw [slopeMajorant, ← hq]; ring
        have h3 := (convex_segment y p).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (fun z hzs => (h i a b z ha hab (hz z hzs).2).1) hb (left_mem_segment ℝ y p)
          (right_mem_segment ℝ y p)
        rw [Real.norm_eq_abs] at h3
        have hm := slopeMajorant_nonneg t y
        calc _ ≤ _ := h3
          _ ≤ C * (b - a) * (4 * slopeMajorant t y) * 1 := by gcongr
          _ ≤ C * (b - a) * (4 * slopeMajorant t y) * (11 * ℓ) := by gcongr; linarith
          _ = _ := by rw [hD]; ring
      · rw [indicator_of_notMem (show nearest y ∉ {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}
          from hfar), zero_sub, abs_neg]
        have hyn : ‖y‖ ≤ 11 * ℓ := by
          have := norm_sub_norm_le y p
          rw [norm_sub_rev] at this
          linarith [not_lt.1 hfar]
        have k1 : 1 ≤ 11 * ℓ * ‖y‖⁻¹ := by rw [← div_eq_mul_inv, one_le_div hy0]; exact hyn
        have k3 : Real.exp (-(t * ‖y‖ / 2)) ≤ Real.exp (-(t * ‖y‖ / 4)) := by
          refine Real.exp_le_exp.2 ?_
          have : 0 ≤ t * ‖y‖ := by positivity
          linarith
        calc _ ≤ _ := (h i a b y ha hab hy).2.1
          _ ≤ C * (b - a) * (q * Real.exp (-(t * ‖y‖ / 4))) * 1 := by rw [mul_one]; gcongr
          _ ≤ C * (b - a) * (q * Real.exp (-(t * ‖y‖ / 4))) * (4 * (11 * ℓ * ‖y‖⁻¹)) := by
              gcongr; linarith
          _ = _ := by rw [hD, slopeMajorant, ← hq]; ring)
  refine ⟨s1, ?_⟩
  have e3 : ∫ x, slopeDiff i a b x = (8 * Real.pi)⁻¹ * Real.log (b / a) := e1
  rw [e3, integral_const_mul, e2] at s2
  refine s2.trans ?_
  have : 0 ≤ (ℓ : ℝ) * ((b - a) / t) := by positivity
  calc _ = 44 * C * (∫ x, slopeMajorant 1 x) * (ℓ * ((b - a) / t)) := by rw [hD]; ring
    _ ≤ _ := by rw [mul_assoc (_ + 1)]; gcongr; linarith

end PlanarDrift.CouplingB
