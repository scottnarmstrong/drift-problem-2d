module

public import PlanarDrift.Proofs.Excess.Contraction.Interior
public import PlanarDrift.Proofs.Good.RatiosA.Potential

/-! Target `Good.RingPotential` (`x.s8.psi`, §8.5): the radial solution `φ_s` of
`-Δφ_s = ψ_s - ψ_{2s}`. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped Real Laplacian Gradient RealInnerProductSpace

namespace PlanarDrift

namespace RatiosA

theorem contDiff_ringPotential_one : ContDiff ℝ (⊤ : ℕ∞) (ringPotential 1) := by
  rw [funext ringPotential_one]
  exact contDiff_prof.comp (contDiff_norm_sq ℝ)

theorem ringPotential_one_of_ge {y : Plane} (h : 2 ≤ ‖y‖) : ringPotential 1 y = 0 := by
  rw [ringPotential_one, prof_of_ge (by nlinarith)]

theorem ringPotential_one_of_le {y : Plane} (h : ‖y‖ ≤ 1 / 2) :
    ringPotential 1 y = ringPotential 1 0 := by
  rw [ringPotential_one, ringPotential_one, prof_of_le (by positivity)
    (by nlinarith [norm_nonneg y]), norm_zero, zero_pow two_ne_zero]

theorem hasCompactSupport_ringPotential_one : HasCompactSupport (ringPotential 1) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Plane) 2) fun y hy =>
    ringPotential_one_of_ge (by
      rw [mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le)

theorem isTest_ringPotential_one : IsTest univ (ringPotential 1) :=
  ⟨contDiff_ringPotential_one, hasCompactSupport_ringPotential_one, subset_univ _⟩

theorem partial_ringPotential_one (y : Plane) (i : Fin 2) :
    fderiv ℝ (ringPotential 1) y (EuclideanSpace.single i 1) =
      -(1 / 2 * (quo (‖y‖ ^ 2) * y i)) := by
  have h := (hasDerivAt_prof (‖y‖ ^ 2)).comp_hasFDerivAt y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  rw [funext ringPotential_one]
  have h' : HasFDerivAt (fun y : Plane => prof (‖y‖ ^ 2)) _ y := h
  rw [h'.fderiv]
  simp [EuclideanSpace.inner_single_right]
  ring

theorem laplacian_ringPotential_one (y : Plane) :
    Δ (ringPotential 1) y = ringDensity 2 y - ringDensity 1 y := by
  have hq : HasDerivAt quo (deriv quo (‖y‖ ^ 2)) (‖y‖ ^ 2) :=
    (contDiff_quo.differentiable (by simp) _).hasDerivAt
  have h1 : quo (‖y‖ ^ 2) + ‖y‖ ^ 2 * deriv quo (‖y‖ ^ 2) = gam (‖y‖ ^ 2) := by
    have h2 := (hasDerivAt_id (‖y‖ ^ 2)).mul hq
    have h3 : HasDerivAt mas (1 * quo (‖y‖ ^ 2) + ‖y‖ ^ 2 * deriv quo (‖y‖ ^ 2)) (‖y‖ ^ 2) :=
      h2.congr_of_eventuallyEq (.of_forall fun u => (mul_quo u).symm)
    rw [← h3.unique (hasDerivAt_mas _), one_mul]
  have h4 : ∀ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ (ringPotential 1) y
      (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) =
      -(1 / 2 * (quo (‖y‖ ^ 2) + 2 * (deriv quo (‖y‖ ^ 2) * y i ^ 2))) := by
    intro i
    simp only [partial_ringPotential_one]
    have h5' := hq.comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have h5 : HasFDerivAt (fun y : Plane => quo (‖y‖ ^ 2)) _ y := h5'
    have h6 : HasFDerivAt (fun y : Plane => y i) (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt
    have h7 : HasFDerivAt (fun y : Plane => -(1 / 2 * (quo (‖y‖ ^ 2) * y i))) _ y :=
      ((h5.mul h6).const_mul (1 / 2)).neg
    rw [h7.fderiv]
    simp [EuclideanSpace.inner_single_right]
    ring
  rw [Contraction.laplacian_eq_partial isTest_ringPotential_one, Fin.sum_univ_two, h4, h4,
    ← neg_sub, ringDensity_sub, ← h1]
  have h8 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  linear_combination (-deriv quo (‖y‖ ^ 2)) * h8.symm

theorem ringPotential_scale {s : ℝ} (hs : 0 < s) (y : Plane) :
    ringPotential s y = ringPotential 1 (s⁻¹ • y) := by
  have h1 : ∀ t : ℝ, ∫ z in ball (0 : Plane) (s * t),
      (ringDensity s z - ringDensity (2 * s) z) =
      ∫ z in ball (0 : Plane) t, (ringDensity 1 z - ringDensity (2 * 1) z) := by
    intro t
    have h2 := Measure.setIntegral_comp_smul_of_pos volume
      (fun z : Plane => ringDensity s z - ringDensity (2 * s) z) (ball 0 t) hs
    rw [_root_.smul_ball hs.ne', smul_zero, Real.norm_of_nonneg hs.le, finrank_euclideanSpace_fin,
      smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (by positivity), ← integral_const_mul] at h2
    rw [← h2]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [ringDensity, smul_smul, mul_inv, inv_mul_cancel₀ hs.ne', mul_assoc, mul_one,
      inv_one]
    field_simp
  rw [ringPotential, ringPotential, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
  have h3 := integral_comp_mul_left_Ioi' (fun t => (2 * π * t)⁻¹ * ∫ z in ball (0 : Plane) t,
    (ringDensity s z - ringDensity (2 * s) z)) (s⁻¹ * ‖y‖) hs
  rw [mul_inv_cancel_left₀ hs.ne'] at h3
  rw [← h3, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [h1]
  rw [← mul_assoc]
  congr 1
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · field_simp

theorem contDiff_ringPotential {s : ℝ} (hs : 0 < s) : ContDiff ℝ (⊤ : ℕ∞) (ringPotential s) := by
  rw [funext (ringPotential_scale hs)]
  exact contDiff_ringPotential_one.comp (contDiff_const_smul _)

theorem laplacian_ringPotential {s : ℝ} (hs : 0 < s) (y : Plane) :
    Δ (ringPotential s) y = ringDensity (2 * s) y - ringDensity s y := by
  have h1 : Δ (ringPotential s) y = s⁻¹ ^ 2 * Δ (ringPotential 1) (s⁻¹ • y) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 2) ℝ),
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 2) ℝ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [funext (ringPotential_scale hs), congrFun (iteratedFDeriv_comp_const_smul s⁻¹
      (contDiff_infty.1 contDiff_ringPotential_one 2)) y]
    rfl
  rw [h1, laplacian_ringPotential_one, ringDensity_scale s, ringDensity_scale (2 * s),
    ringDensity_scale 2, mul_inv, mul_smul]
  ring

end RatiosA

open RatiosA in
theorem Good.RingPotential.proof : Good.RingPotential.Stmt := by
  have hb : ∀ i : ℕ, ∃ C, ∀ y, ‖iteratedFDeriv ℝ i (ringPotential 1) y‖ ≤ C := fun i =>
    (hasCompactSupport_ringPotential_one.iteratedFDeriv i).exists_bound_of_continuous
      (contDiff_ringPotential_one.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose C hC using hb
  refine ⟨C, fun s hs => ⟨contDiff_ringPotential hs, fun y hy => ?_, fun y hy => ?_,
    laplacian_ringPotential hs, ringPotential_scale hs, fun i y => ?_⟩⟩
  · rw [ringPotential_scale hs, ringPotential_one_of_ge]
    rwa [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_eq_div, le_div_iff₀ hs]
  · rw [ringPotential_scale hs, ringPotential_scale hs 0, smul_zero, ringPotential_one_of_le]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_eq_div, div_le_iff₀ hs]
    linarith
  · rw [funext (ringPotential_scale hs), congrFun (iteratedFDeriv_comp_const_smul s⁻¹
      (contDiff_infty.1 contDiff_ringPotential_one i)) y, norm_smul, norm_pow, norm_inv,
      Real.norm_of_nonneg hs.le, inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hC i _) (by positivity)

end PlanarDrift
