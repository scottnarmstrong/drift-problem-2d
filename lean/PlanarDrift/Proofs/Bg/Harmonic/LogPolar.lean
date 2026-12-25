module

public import PlanarDrift.Proofs.Bg.Harmonic.Polar
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The Fourier coefficients of a function on the circles `y + eˣ (cos θ, sin θ)`. In the
coordinates `(x, θ)` the Laplacian is `e^{-2x} (∂ₓ² + ∂_θ²)`, so that the coefficient `c` with the
weight `cos (jθ - α)` satisfies `c'' = j² c + e^{2x} ∫ cos (jθ - α) Δh`. For `Bg.CircleMean`
(`j = 0`, §11.3) and `Bg.FourierCircle` (§8.5). -/

public section

open MeasureTheory Set Filter Topology
open scoped Real Laplacian

namespace PlanarDrift.Harmonic

/-- Differentiation under the integral over the angle, for a jointly continuous derivative. -/
theorem hasDerivAt_integral_angle {F F' : ℝ → ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) {x₀ : ℝ}
    (hx₀ : x₀ ∈ S) (hF : ∀ x ∈ S, Continuous (F x))
    (hd : ∀ x ∈ S, ∀ θ, HasDerivAt (fun x => F x θ) (F' x θ) x)
    (hF' : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (S ×ˢ univ)) :
    HasDerivAt (fun x => ∫ θ in (-π)..π, F x θ) (∫ θ in (-π)..π, F' x₀ θ) x₀ := by
  obtain ⟨δ, hδ, hδS⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hS.mem_nhds hx₀)
  have hK : IsCompact (Metric.closedBall x₀ δ ×ˢ Icc (-π) π) :=
    (isCompact_closedBall x₀ δ).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hF'.mono (prod_mono hδS (subset_univ _)))
  have hle : -π ≤ π := by linarith [Real.pi_pos]
  have hF'x : Continuous (F' x₀) := by
    have := hF'.comp_continuous (f := fun θ : ℝ => (x₀, θ)) (by fun_prop)
      (fun θ => ⟨hx₀, mem_univ _⟩)
    exact this
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ => C) (Metric.closedBall_mem_nhds x₀ hδ) ?_
    ((hF x₀ hx₀).intervalIntegrable _ _) hF'x.aestronglyMeasurable ?_ intervalIntegrable_const
    ?_).2
  · filter_upwards [hS.mem_nhds hx₀] with x hx using (hF x hx).aestronglyMeasurable
  · refine .of_forall fun θ hθ x hx => hC (x, θ) ⟨hx, ?_⟩
    rw [uIoc_of_le hle] at hθ
    exact ⟨hθ.1.le, hθ.2⟩
  · exact .of_forall fun θ _ x hx => hd x (hδS hx) θ

/-- The Laplacian in the orthonormal frame `ang θ`, `angD θ`. -/
theorem laplacian_eq_ang (h : Plane → ℝ) (x : Plane) (θ : ℝ) :
    Δ h x = fderiv ℝ (fderiv ℝ h) x (ang θ) (ang θ) +
      fderiv ℝ (fderiv ℝ h) x (angD θ) (angD θ) := by
  have e1 : Δ h x = ∑ i : Fin 2, fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis h
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp [iteratedFDeriv_two_apply]
  have e2 : ang θ = Real.cos θ • EuclideanSpace.single 0 1 +
      Real.sin θ • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [ang]
  have e3 : angD θ = (-Real.sin θ) • EuclideanSpace.single 0 1 +
      Real.cos θ • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [angD]
  rw [e1, e2, e3, Fin.sum_univ_two]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  linear_combination (-(fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1) + fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 1 1))) * Real.sin_sq_add_cos_sq θ

/-- The point with the polar coordinates `(eˣ, θ)` around `y`. -/
@[expose] noncomputable def pt (y : Plane) (x θ : ℝ) : Plane := y + Real.exp x • ang θ

theorem continuous_pt (y : Plane) : Continuous fun p : ℝ × ℝ => pt y p.1 p.2 :=
  continuous_const.add ((Real.continuous_exp.comp continuous_fst).smul
    (continuous_ang.comp continuous_snd))

theorem hasDerivAt_pt_left (y : Plane) (x θ : ℝ) :
    HasDerivAt (fun x => pt y x θ) (Real.exp x • ang θ) x :=
  ((Real.hasDerivAt_exp x).smul_const (ang θ)).const_add y

theorem hasDerivAt_pt_right (y : Plane) (x θ : ℝ) :
    HasDerivAt (fun θ => pt y x θ) (Real.exp x • angD θ) θ :=
  ((hasDerivAt_ang θ).const_smul (Real.exp x)).const_add y

/-- The Fourier coefficient on the circle of radius `eˣ`, with the weight `cos (jθ - α)`. -/
@[expose] noncomputable def coeff (h : Plane → ℝ) (y : Plane) (j : ℤ) (α x : ℝ) : ℝ :=
  ∫ θ in (-π)..π, Real.cos (j * θ - α) * h (pt y x θ)

/-- The derivative of `coeff` in `x`. -/
@[expose] noncomputable def coeffD (h : Plane → ℝ) (y : Plane) (j : ℤ) (α x : ℝ) : ℝ :=
  ∫ θ in (-π)..π, Real.cos (j * θ - α) * fderiv ℝ h (pt y x θ) (Real.exp x • ang θ)

variable {h : Plane → ℝ} {U : Set Plane} {y : Plane} {S : Set ℝ}

theorem hasDerivAt_coeff (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) (hS : IsOpen S)
    (hSU : ∀ x ∈ S, ∀ θ, pt y x θ ∈ U) (j : ℤ) (α : ℝ) {x : ℝ} (hx : x ∈ S) :
    HasDerivAt (coeff h y j α) (coeffD h y j α x) x := by
  have hd : ∀ z ∈ U, HasFDerivAt h (fderiv ℝ h z) z := fun z hz =>
    ((hh.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hc1 : ContinuousOn (fderiv ℝ h) U := hh.continuousOn_fderiv_of_isOpen hU (by norm_num)
  refine hasDerivAt_integral_angle (F := fun x θ => Real.cos (j * θ - α) * h (pt y x θ))
    (F' := fun x θ => Real.cos (j * θ - α) * fderiv ℝ h (pt y x θ) (Real.exp x • ang θ))
    hS hx (fun x hx => ?_) (fun x hx θ => ?_) ?_
  · exact (by fun_prop : Continuous fun θ : ℝ => Real.cos (j * θ - α)).mul
      (hh.continuousOn.comp_continuous ((continuous_pt y).comp (Continuous.prodMk_right x))
        (hSU x hx))
  · exact ((hd _ (hSU x hx θ)).comp_hasDerivAt x (hasDerivAt_pt_left y x θ)).const_mul _
  · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.clm_apply
      (hc1.comp (continuous_pt y).continuousOn fun p hp => hSU _ hp.1 _) ?_)
    exact ((Real.continuous_exp.comp continuous_fst).smul
      (continuous_ang.comp continuous_snd)).continuousOn

private theorem continuous_radial : Continuous fun p : ℝ × ℝ => Real.exp p.1 • ang p.2 :=
  (Real.continuous_exp.comp continuous_fst).smul (continuous_ang.comp continuous_snd)

private theorem continuous_smul_ang (x : ℝ) : Continuous fun θ => Real.exp x • ang θ :=
  continuous_radial.comp (Continuous.prodMk_right x)

private theorem continuous_smul_angD (x : ℝ) : Continuous fun θ => Real.exp x • angD θ := by
  have := continuous_angD
  fun_prop

private theorem hasFDerivAt_fderiv (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) {z : Plane}
    (hz : z ∈ U) : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) z) z :=
  (((hh.fderiv_of_isOpen (m := 1) hU (by norm_num)).contDiffAt
    (hU.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt

private theorem hasDerivAt_radial (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) {x θ : ℝ}
    (hx : pt y x θ ∈ U) : HasDerivAt (fun x => fderiv ℝ h (pt y x θ) (Real.exp x • ang θ))
      (fderiv ℝ (fderiv ℝ h) (pt y x θ) (Real.exp x • ang θ) (Real.exp x • ang θ) +
        fderiv ℝ h (pt y x θ) (Real.exp x • ang θ)) x := by
  have h1 : HasDerivAt (fun x => fderiv ℝ h (pt y x θ))
      (fderiv ℝ (fderiv ℝ h) (pt y x θ) (Real.exp x • ang θ)) x :=
    (hasFDerivAt_fderiv hU hh hx).comp_hasDerivAt x (hasDerivAt_pt_left y x θ)
  exact h1.clm_apply ((Real.hasDerivAt_exp x).smul_const (ang θ))

private theorem hasDerivAt_angular (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) {x θ : ℝ}
    (hx : pt y x θ ∈ U) : HasDerivAt (fun θ => fderiv ℝ h (pt y x θ) (Real.exp x • angD θ))
      (fderiv ℝ (fderiv ℝ h) (pt y x θ) (Real.exp x • angD θ) (Real.exp x • angD θ) -
        fderiv ℝ h (pt y x θ) (Real.exp x • ang θ)) θ := by
  have h1 : HasDerivAt (fun θ => fderiv ℝ h (pt y x θ))
      (fderiv ℝ (fderiv ℝ h) (pt y x θ) (Real.exp x • angD θ)) θ :=
    (hasFDerivAt_fderiv hU hh hx).comp_hasDerivAt θ (hasDerivAt_pt_right y x θ)
  refine (h1.clm_apply ((hasDerivAt_angD θ).const_smul (Real.exp x))).congr_deriv ?_
  rw [smul_neg, map_neg, sub_eq_add_neg]
  rfl

private theorem continuousOn_fderiv (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) :
    ContinuousOn (fderiv ℝ h) U := hh.continuousOn_fderiv_of_isOpen hU (by norm_num)

private theorem continuousOn_fderiv_fderiv (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) :
    ContinuousOn (fderiv ℝ (fderiv ℝ h)) U :=
  (hh.fderiv_of_isOpen (m := 1) hU (by norm_num)).continuousOn_fderiv_of_isOpen hU (by norm_num)

private theorem continuousOn_radial (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U)
    (hSU : ∀ x ∈ S, ∀ θ, pt y x θ ∈ U) : ContinuousOn (fun p : ℝ × ℝ =>
      fderiv ℝ (fderiv ℝ h) (pt y p.1 p.2) (Real.exp p.1 • ang p.2) (Real.exp p.1 • ang p.2) +
        fderiv ℝ h (pt y p.1 p.2) (Real.exp p.1 • ang p.2)) (S ×ˢ univ) := by
  have hm : MapsTo (fun p : ℝ × ℝ => pt y p.1 p.2) (S ×ˢ univ) U := fun p hp => hSU _ hp.1 _
  have a1 : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ h (pt y p.1 p.2)) (S ×ˢ univ) :=
    (continuousOn_fderiv hU hh).comp (continuous_pt y).continuousOn hm
  have a2 : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ h) (pt y p.1 p.2)) (S ×ˢ univ) :=
    (continuousOn_fderiv_fderiv hU hh).comp (continuous_pt y).continuousOn hm
  exact ((a2.clm_apply continuous_radial.continuousOn).clm_apply
    continuous_radial.continuousOn).add (a1.clm_apply continuous_radial.continuousOn)

private theorem hasDerivAt_coeffD_aux (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) (hS : IsOpen S)
    (hSU : ∀ x ∈ S, ∀ θ, pt y x θ ∈ U) (j : ℤ) (α : ℝ) {x : ℝ} (hx : x ∈ S) :
    HasDerivAt (coeffD h y j α) (∫ θ in (-π)..π, Real.cos (j * θ - α) *
      (fderiv ℝ (fderiv ℝ h) (pt y x θ) (Real.exp x • ang θ) (Real.exp x • ang θ) +
        fderiv ℝ h (pt y x θ) (Real.exp x • ang θ))) x := by
  refine hasDerivAt_integral_angle
    (F := fun x θ => Real.cos (j * θ - α) * fderiv ℝ h (pt y x θ) (Real.exp x • ang θ))
    (F' := fun x θ => Real.cos (j * θ - α) *
      (fderiv ℝ (fderiv ℝ h) (pt y x θ) (Real.exp x • ang θ) (Real.exp x • ang θ) +
        fderiv ℝ h (pt y x θ) (Real.exp x • ang θ))) hS hx (fun x hx => ?_) (fun x hx θ => ?_) ?_
  · have hw : Continuous fun θ : ℝ => Real.cos (j * θ - α) := by fun_prop
    have h1 : Continuous fun θ => fderiv ℝ h (pt y x θ) :=
      (continuousOn_fderiv hU hh).comp_continuous
        ((continuous_pt y).comp (Continuous.prodMk_right x)) (hSU x hx)
    exact hw.mul (h1.clm_apply (continuous_smul_ang x))
  · exact (hasDerivAt_radial hU hh (hSU x hx θ)).const_mul _
  · have hw : ContinuousOn (fun p : ℝ × ℝ => Real.cos (j * p.2 - α)) (S ×ˢ univ) := by fun_prop
    exact hw.mul (continuousOn_radial hU hh hSU)

/-- Integration by parts in the angle. -/
private theorem integral_angular (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) {x : ℝ}
    (hx : ∀ θ, pt y x θ ∈ U) (j : ℤ) (α : ℝ) :
    ∫ θ in (-π)..π, Real.cos (j * θ - α) *
      (fderiv ℝ (fderiv ℝ h) (pt y x θ) (Real.exp x • angD θ) (Real.exp x • angD θ) -
        fderiv ℝ h (pt y x θ) (Real.exp x • ang θ)) = -(j ^ 2 * coeff h y j α x) := by
  have hw : Continuous fun θ : ℝ => Real.cos (j * θ - α) := by fun_prop
  have hw' : Continuous fun θ : ℝ => Real.sin (j * θ - α) := by fun_prop
  have hpt : Continuous (pt y x) := (continuous_pt y).comp (Continuous.prodMk_right x)
  have c1 : Continuous fun θ => fderiv ℝ h (pt y x θ) :=
    (continuousOn_fderiv hU hh).comp_continuous hpt hx
  have c2 : Continuous fun θ => fderiv ℝ (fderiv ℝ h) (pt y x θ) :=
    (continuousOn_fderiv_fderiv hU hh).comp_continuous hpt hx
  have c22 := (c2.clm_apply (continuous_smul_angD x)).clm_apply (continuous_smul_angD x)
  have c11 := c1.clm_apply (continuous_smul_ang x)
  have hcos : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => Real.cos (j * θ - α))
      (-(j * Real.sin (j * θ - α))) θ := fun θ => by
    have := (Real.hasDerivAt_cos (j * θ - α)).comp θ
      (((hasDerivAt_id θ).const_mul (j : ℝ)).sub_const α)
    refine this.congr_deriv ?_
    simp; ring
  have hsin : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => j * Real.sin (j * θ - α))
      (j ^ 2 * Real.cos (j * θ - α)) θ := fun θ => by
    have := ((Real.hasDerivAt_sin (j * θ - α)).comp θ
      (((hasDerivAt_id θ).const_mul (j : ℝ)).sub_const α)).const_mul (j : ℝ)
    refine this.congr_deriv ?_
    simp; ring
  have hG : ∀ θ, HasDerivAt (fun θ => h (pt y x θ))
      (fderiv ℝ h (pt y x θ) (Real.exp x • angD θ)) θ := fun θ =>
    (((hh.contDiffAt (hU.mem_nhds (hx θ))).differentiableAt
      (by norm_num)).hasFDerivAt).comp_hasDerivAt θ (hasDerivAt_pt_right y x θ)
  have hb : angD (-π) = angD π := by simp [angD]
  have hp : pt y x (-π) = pt y x π := by simp [pt, ang]
  have hcp : Real.cos (j * (-π) - α) = Real.cos (j * π - α) := by
    rw [← Real.cos_add_int_mul_two_pi (j * (-π) - α) j]; congr 1; ring
  have hsp : Real.sin (j * (-π) - α) = Real.sin (j * π - α) := by
    rw [← Real.sin_add_int_mul_two_pi (j * (-π) - α) j]; congr 1; ring
  have i1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -π) (b := π)
    (fun θ _ => hcos θ) (fun θ _ => hasDerivAt_angular hU hh (hx θ))
    ((continuous_const.mul hw').neg.intervalIntegrable _ _)
    ((c22.sub c11).intervalIntegrable _ _)
  have i2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -π) (b := π)
    (fun θ _ => hsin θ) (fun θ _ => hG θ)
    ((continuous_const.mul hw).intervalIntegrable _ _)
    ((c1.clm_apply (continuous_smul_angD x)).intervalIntegrable _ _)
  rw [hp, hcp, hb, sub_self, zero_sub] at i1
  rw [hp, hsp, sub_self, zero_sub] at i2
  simp only [neg_mul, intervalIntegral.integral_neg, neg_neg] at i1
  rw [i1, i2, coeff, ← intervalIntegral.integral_const_mul]
  simp only [mul_assoc]

theorem hasDerivAt_coeffD (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) (hS : IsOpen S)
    (hSU : ∀ x ∈ S, ∀ θ, pt y x θ ∈ U) (j : ℤ) (α : ℝ) {x : ℝ} (hx : x ∈ S) :
    HasDerivAt (coeffD h y j α) (j ^ 2 * coeff h y j α x +
      Real.exp x ^ 2 * ∫ θ in (-π)..π, Real.cos (j * θ - α) * Δ h (pt y x θ)) x := by
  refine (hasDerivAt_coeffD_aux hU hh hS hSU j α hx).congr_deriv ?_
  have hw : Continuous fun θ : ℝ => Real.cos (j * θ - α) := by fun_prop
  have hpt : Continuous (pt y x) := (continuous_pt y).comp (Continuous.prodMk_right x)
  have c1 : Continuous fun θ => fderiv ℝ h (pt y x θ) :=
    (continuousOn_fderiv hU hh).comp_continuous hpt (hSU x hx)
  have c2 : Continuous fun θ => fderiv ℝ (fderiv ℝ h) (pt y x θ) :=
    (continuousOn_fderiv_fderiv hU hh).comp_continuous hpt (hSU x hx)
  have c22 := (c2.clm_apply (continuous_smul_angD x)).clm_apply (continuous_smul_angD x)
  have c33 := (c2.clm_apply (continuous_smul_ang x)).clm_apply (continuous_smul_ang x)
  have c11 := c1.clm_apply (continuous_smul_ang x)
  have e4 : ∀ θ, Real.exp x ^ 2 * Δ h (pt y x θ) =
      fderiv ℝ (fderiv ℝ h) (pt y x θ) (Real.exp x • ang θ) (Real.exp x • ang θ) +
      fderiv ℝ (fderiv ℝ h) (pt y x θ) (Real.exp x • angD θ) (Real.exp x • angD θ) := fun θ => by
    rw [laplacian_eq_ang h _ θ]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [← neg_neg ((j : ℝ) ^ 2 * coeff h y j α x), ← integral_angular hU hh (hSU x hx),
    neg_add_eq_sub, eq_sub_iff_add_eq, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_add ((hw.mul (c33.add c11)).intervalIntegrable _ _)
    ((hw.mul (c22.sub c11)).intervalIntegrable _ _)).symm.trans ?_
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  linear_combination (-Real.cos (j * θ - α)) * e4 θ

end PlanarDrift.Harmonic
