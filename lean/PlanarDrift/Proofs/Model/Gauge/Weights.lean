module

public import PlanarDrift.Statements.Bg.Kernels
public import PlanarDrift.Proofs.Bg.Kernels.Radial

/-! Integrals of the kernels with exponential weights (`u.model.res.decay`, §5.1): everything
is compared with the profile `(1 + R/|z|) e^{-a|z|}`, whose integral is at most
`K (a⁻² + R a⁻¹)`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarDrift.GaugeLemmas

/-- The function with which all kernels are compared. -/
@[expose] noncomputable def profile (a R : ℝ) (z : Plane) : ℝ :=
  (1 + R / ‖z‖) * Real.exp (-(a * ‖z‖))

theorem profile_nonneg {a R : ℝ} (hR : 0 ≤ R) (z : Plane) : 0 ≤ profile a R z := by
  unfold profile; positivity

/-- The exponential weight is integrable on the plane. -/
theorem integrable_exp {a : ℝ} (ha : 0 < a) :
    Integrable fun x : Plane => Real.exp (-(a * ‖x‖)) := by
  simpa using Kernels.integrable_norm_rpow_mul_exp (a := 0) (by norm_num) ha

private theorem integrable_inv {a : ℝ} (ha : 0 < a) :
    Integrable fun x : Plane => ‖x‖⁻¹ * Real.exp (-(a * ‖x‖)) := by
  simpa [Real.rpow_neg_one] using Kernels.integrable_norm_rpow_mul_exp (a := 1) (by norm_num) ha

theorem integrable_profile {a : ℝ} (ha : 0 < a) (R : ℝ) : Integrable (profile a R) := by
  refine ((integrable_exp ha).add ((integrable_inv ha).const_mul R)).congr (.of_forall fun z => ?_)
  simp only [Pi.add_apply, profile]
  ring

/-- The integral of the profile. -/
theorem exists_integral_profile : ∃ K : ℝ, 0 < K ∧ ∀ a R : ℝ, 0 < a → 0 ≤ R →
    ∫ z, profile a R z ≤ K * ((a ^ 2)⁻¹ + R * a⁻¹) := by
  set K0 := ∫ x : Plane, Real.exp (-(1 * ‖x‖)) with hK0
  set K1 := ∫ x : Plane, ‖x‖⁻¹ * Real.exp (-(1 * ‖x‖)) with hK1
  have p0 : 0 ≤ K0 := integral_nonneg fun x => (Real.exp_nonneg _)
  have p1 : 0 ≤ K1 := integral_nonneg fun x => by positivity
  refine ⟨K0 + K1 + 1, by positivity, fun a R ha hR => ?_⟩
  have hd : Module.finrank ℝ Plane = 2 := by simp
  have e0 : ∫ x : Plane, Real.exp (-(a * ‖x‖)) = (a ^ 2)⁻¹ * K0 := by
    have h := Measure.integral_comp_smul (volume : Measure Plane)
      (fun x : Plane => Real.exp (-(1 * ‖x‖))) a
    rw [hd, abs_of_pos (by positivity), smul_eq_mul, ← hK0] at h
    rw [← h]
    simp only [norm_smul, Real.norm_of_nonneg ha.le, one_mul]
  have e1 : ∫ x : Plane, ‖x‖⁻¹ * Real.exp (-(a * ‖x‖)) = a⁻¹ * K1 := by
    have h := Measure.integral_comp_smul (volume : Measure Plane)
      (fun x : Plane => ‖x‖⁻¹ * Real.exp (-(1 * ‖x‖))) a
    rw [hd, abs_of_pos (by positivity), smul_eq_mul, ← hK1] at h
    simp only [norm_smul, Real.norm_of_nonneg ha.le, one_mul, mul_inv, mul_assoc] at h
    rw [integral_const_mul] at h
    have h2 : ∫ x : Plane, ‖x‖⁻¹ * Real.exp (-(a * ‖x‖)) = a * ((a ^ 2)⁻¹ * K1) := by
      rw [← h, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    rw [h2]
    field_simp
  have e2 : ∫ z, profile a R z = (a ^ 2)⁻¹ * K0 + R * (a⁻¹ * K1) := by
    rw [← e0, ← e1, ← integral_const_mul, ← integral_add (integrable_exp ha)
      ((integrable_inv ha).const_mul R)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [profile]
    ring
  rw [e2]
  have h1 : 0 ≤ (a ^ 2)⁻¹ := by positivity
  have h2 : 0 ≤ R * a⁻¹ := by positivity
  nlinarith

theorem posLog_le {t : ℝ} (ht : 0 ≤ t) : Real.posLog t ≤ t := by
  rw [Real.posLog_def]
  exact max_le ht (Real.log_le_self ht)

theorem lintegral_profile {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    ∫⁻ z, ENNReal.ofReal (profile a R z) = ENNReal.ofReal (∫ z, profile a R z) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_profile ha R)
    (.of_forall fun z => profile_nonneg hR z)).symm

/-- The kernel of `(θ-Δ)⁻¹` and its gradient, compared with the profile. -/
theorem exists_yukawa_le (h : Bg.YukawaDeriv.Stmt) : ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (x : Plane), 0 < θ →
    x ≠ 0 → yukawa θ x ≤ C * profile (√θ / 2) (√θ)⁻¹ x ∧
      ‖∇ (yukawa θ) x‖ ≤ C * ‖x‖⁻¹ * Real.exp (-(√θ / 2 * ‖x‖)) := by
  obtain ⟨-, ⟨C, hC⟩, hD⟩ := h
  obtain ⟨D, hD⟩ := hD 1 le_rfl
  refine ⟨max (max C D) 1, by positivity, fun θ x hθ hx => ?_⟩
  have hs : 0 < √θ := Real.sqrt_pos.2 hθ
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e : √θ * ‖x‖ / 2 = √θ / 2 * ‖x‖ := by ring
  constructor
  · refine (hC θ x hθ hx).trans ?_
    rw [e, profile, ← mul_assoc]
    have h1 : Real.posLog (√θ * ‖x‖)⁻¹ ≤ (√θ)⁻¹ / ‖x‖ := by
      rw [mul_inv, ← div_eq_mul_inv]
      exact posLog_le (by positivity)
    have h2 : 0 ≤ Real.posLog (√θ * ‖x‖)⁻¹ := Real.posLog_nonneg
    gcongr
    exact (le_max_left C D).trans (le_max_left _ _)
  · have h1 := hD θ x hθ hx
    rw [e, pow_one, norm_iteratedFDeriv_one] at h1
    rw [show ‖∇ (yukawa θ) x‖ = ‖fderiv ℝ (yukawa θ) x‖ from
      (InnerProductSpace.toDual ℝ Plane).symm.norm_map _]
    refine h1.trans ?_
    rw [div_eq_mul_inv]
    gcongr
    exact (le_max_right C D).trans (le_max_left _ _)

end PlanarDrift.GaugeLemmas
