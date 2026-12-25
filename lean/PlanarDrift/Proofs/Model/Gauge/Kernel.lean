module

public import PlanarDrift.Proofs.Model.Gauge.Weights
public import PlanarDrift.Statements.Model.Resolvent

/-! The kernel of the resolvent in the plane with an exponential weight, integrated over either
variable, from `Resolvent.Kernel` (`u.model.res.decay`, §5.1), and first consequences for the
density. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.GaugeLemmas

/-- The density of `resolventLaw η b r x` at `y`. -/
@[expose] noncomputable def lawKer (η : ℝ) (b : Plane → Plane) (r : ℝ) (x y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ 2)⁻¹ * greenDensity η b (r ^ 2)⁻¹ x y

/-- The kernel of `P_r` with a weight, integrated over either variable. -/
theorem exists_lawKer_weight (h : Resolvent.Kernel.Stmt) (A : ℝ) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    Measurable (Function.uncurry (lawKer η b r)) ∧
    (∀ y, ∫⁻ x, lawKer η b r x y * ENNReal.ofReal (Real.exp (c * ‖x - y‖ / r)) ≤
      ENNReal.ofReal C) ∧
    ∀ x, ∫⁻ y, lawKer η b r x y * ENNReal.ofReal (Real.exp (c * ‖x - y‖ / r)) ≤
      ENNReal.ofReal C := by
  obtain ⟨C₀, c, hc, hK⟩ := h A
  obtain ⟨K, hK0, hKp⟩ := exists_integral_profile
  set C := max C₀ 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  refine ⟨C * (K * ((c / 2) ^ 2)⁻¹ + K * (c / 2)⁻¹) + 1, c / 2, by positivity, by positivity,
    fun η r b hη hr hA hb hb1 => ?_⟩
  obtain ⟨hm, hle⟩ := hK η r b hη hr hA hb hb1
  have hp (x y : Plane) (hxy : x ≠ y) :
      lawKer η b r x y * ENNReal.ofReal (Real.exp (c / 2 * ‖x - y‖ / r)) ≤
        ENNReal.ofReal ((r ^ 2)⁻¹ * C) * ENNReal.ofReal (profile (c / 2 / r) r (x - y)) := by
    rw [lawKer]
    refine (mul_le_mul_left (mul_le_mul_right (hle x y hxy) _) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul' (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp (-(c / 2 / r * ‖x - y‖)) =
        Real.exp (-(c * ‖x - y‖ / r)) * Real.exp (c / 2 * ‖x - y‖ / r) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : Real.posLog (r / ‖x - y‖) ≤ r / ‖x - y‖ := posLog_le (by positivity)
    have h2 : 0 ≤ Real.posLog (r / ‖x - y‖) := Real.posLog_nonneg
    rw [profile, e]
    have h3 : C₀ * (1 + Real.posLog (r / ‖x - y‖)) ≤ C * (1 + r / ‖x - y‖) := by
      have : C₀ ≤ C := le_max_left _ _
      gcongr
    calc _ = (r ^ 2)⁻¹ * (C₀ * (1 + Real.posLog (r / ‖x - y‖))) *
          (Real.exp (-(c * ‖x - y‖ / r)) * Real.exp (c / 2 * ‖x - y‖ / r)) := by ring
      _ ≤ (r ^ 2)⁻¹ * (C * (1 + r / ‖x - y‖)) *
          (Real.exp (-(c * ‖x - y‖ / r)) * Real.exp (c / 2 * ‖x - y‖ / r)) := by gcongr
      _ = _ := by ring
  have hi : ENNReal.ofReal ((r ^ 2)⁻¹ * C) * ∫⁻ z, ENNReal.ofReal (profile (c / 2 / r) r z) ≤
      ENNReal.ofReal (C * (K * ((c / 2) ^ 2)⁻¹ + K * (c / 2)⁻¹) + 1) := by
    rw [lintegral_profile (by positivity) hr.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hKp (c / 2 / r) r (by positivity) hr.le
    calc _ ≤ (r ^ 2)⁻¹ * C * (K * (((c / 2 / r) ^ 2)⁻¹ + r * (c / 2 / r)⁻¹)) := by gcongr
      _ = C * (K * ((c / 2) ^ 2)⁻¹ + K * (c / 2)⁻¹) := by field_simp
      _ ≤ _ := by linarith
  refine ⟨hm.const_mul _, fun y => ?_, fun x => ?_⟩
  · refine (lintegral_mono_ae (g := fun x => ENNReal.ofReal ((r ^ 2)⁻¹ * C) *
      ENNReal.ofReal (profile (c / 2 / r) r (x - y))) ?_).trans ?_
    · filter_upwards [Measure.ae_ne volume y] with x hx using hp x y hx
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (profile (c / 2 / r) r z)) y]
      exact hi
  · refine (lintegral_mono_ae (g := fun y => ENNReal.ofReal ((r ^ 2)⁻¹ * C) *
      ENNReal.ofReal (profile (c / 2 / r) r (x - y))) ?_).trans ?_
    · filter_upwards [Measure.ae_ne volume x] with y hy using hp x y hy.symm
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (profile (c / 2 / r) r z)) x]
      exact hi

theorem resolventLaw_eq (η : ℝ) (b : Plane → Plane) (r : ℝ) (x : Plane) :
    resolventLaw η b r x = volume.withDensity (lawKer η b r x) := by
  rw [resolventLaw, green, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  rfl

/-- The integrals over the first variable are finite, and they are the density. -/
theorem lintegral_lawKer (h : Resolvent.Kernel.Stmt) {η r : ℝ} {b : Plane → Plane} (hη : 0 ≤ η)
    (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (y : Plane) :
    ∫⁻ x, lawKer η b r x y = ENNReal.ofReal (density η b r y) := by
  obtain ⟨C, c, -, hc, hK⟩ := exists_lawKer_weight h (η * r)
  obtain ⟨-, h1, -⟩ := hK η r b hη hr le_rfl hb hb1
  refine (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((lintegral_mono fun x => ?_).trans (h1 y)))).symm
  refine le_mul_of_one_le_right' ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))

theorem density_nonneg (η : ℝ) (b : Plane → Plane) (r : ℝ) (y : Plane) : 0 ≤ density η b r y :=
  ENNReal.toReal_nonneg

/-- The upper bound of the density. -/
theorem exists_density_le (h : Resolvent.Kernel.Stmt) (A : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    Measurable (density η b r) ∧ ∀ y, density η b r y ≤ C := by
  obtain ⟨C, c, hC, hc, hK⟩ := exists_lawKer_weight h A
  refine ⟨C, hC, fun η r b hη hr hA hb hb1 => ?_⟩
  obtain ⟨hm, h1, -⟩ := hK η r b hη hr hA hb hb1
  refine ⟨(hm.lintegral_prod_left' (μ := volume)).ennreal_toReal, fun y => ?_⟩
  refine ENNReal.toReal_le_of_le_ofReal hC.le ((lintegral_mono fun x => ?_).trans (h1 y))
  refine le_mul_of_one_le_right' ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))

end PlanarDrift.GaugeLemmas
