module

public import PlanarDrift.Proofs.Model.Covariance.Fields
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Proof of `Covariance.Marginals.Stmt`, (5.6), §5.2. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open PlanarDrift.SmallA (measurable_smoothing integrable_smoothing)

namespace PlanarDrift

namespace CovFields

variable {η r : ℝ}

theorem apply_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → Plane}
    (hf : Integrable f μ) (i : Fin 2) : (∫ x, f x ∂μ) i = ∫ x, f x i ∂μ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hf).symm

theorem integrable_smoothing_sub (hr : 0 < r) (y : Plane) :
    Integrable fun z => smoothing r (y - z) :=
  (integrable_smoothing hr).comp_sub_left y

theorem lintegral_smoothing_sub (hr : 0 < r) (y : Plane) :
    ∫⁻ z, ‖smoothing r (y - z)‖ₑ = 1 := by
  rw [lintegral_sub_left_eq_self (fun z => ‖smoothing r z‖ₑ) y, lintegral_smoothing hr]

theorem integrable_smul_drift {μ : Measure Plane} {φ : Plane → ℝ} (h : Integrable φ μ) (b : Drift) :
    Integrable (fun z => φ z • b z) μ := by
  refine h.norm.mono' (h.aestronglyMeasurable.smul b.measurable_coe.aestronglyMeasurable)
    (.of_forall fun z => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (b.norm_value_le z)

/-- The first half of the second clause of (5.6). -/
theorem lintegral_metDrift_left_le (hG : Gauge.Duality.Stmt) (hη : 0 ≤ η) (hr : 0 < r) {C : ℝ}
    (b : Drift) (hC : ∀ y, density η b r y ≤ C) (y : Plane) :
    ∫⁻ x, ‖metDrift η b r x y‖ₑ ≤ ENNReal.ofReal C := by
  have hm : Measurable fun z => ‖smoothing r (y - z)‖ₑ :=
    ((measurable_smoothing r).comp (measurable_const.sub measurable_id)).enorm
  calc _ ≤ ∫⁻ x, ∫⁻ z, ‖smoothing r (y - z)‖ₑ ∂(resolventLaw η b r x) := by
        refine lintegral_mono fun x => (enorm_integral_le_lintegral_enorm _).trans ?_
        refine lintegral_mono fun z => ?_
        rw [enorm_smul]
        refine mul_le_of_le_one_right' ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (b.norm_value_le z)
    _ = ∫⁻ z, ENNReal.ofReal (density η b r z) * ‖smoothing r (y - z)‖ₑ :=
        (hG η r b hη hr b.measurable_coe b.norm_value_le).1 _ hm
    _ ≤ ∫⁻ z, ENNReal.ofReal C * ‖smoothing r (y - z)‖ₑ := by
        gcongr with z
        exact hC z
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_smoothing_sub hr, mul_one]

/-- The second half of the second clause of (5.6). -/
theorem smul_integral_metDrift (hM : Model.Measurable.Stmt.{0}) (hL : Resolvent.Law.Stmt)
    (hG : Gauge.Duality.Stmt) (hη : 0 ≤ η) (hr : 0 < r) {C : ℝ} (b : Drift)
    (hc : Continuous (density η b r)) (hC : ∀ y, |density η b r y| ≤ C) (y : Plane) :
    η • ∫ x, metDrift η b r x y = residual η b r y := by
  have hs := integrable_smoothing_sub hr y
  have hbi (i : Fin 2) : Measurable fun z => b z i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp b.measurable_coe
  have hf (i : Fin 2) : Integrable fun z => smoothing r (y - z) * b z i :=
    hs.mul_bdd (c := 1) (hbi i).aestronglyMeasurable
      (.of_forall fun z => (Hoelder.abs_apply_le_norm _ i).trans (b.norm_value_le z))
  obtain ⟨-, hG2⟩ := hG η r b hη hr b.measurable_coe b.norm_value_le
  have hi : Integrable fun x => metDrift η b r x y := by
    refine ⟨((measurable_metDrift hM hL hη hr).comp (by fun_prop :
      Measurable fun x : Plane => (b, x, y))).aestronglyMeasurable, ?_⟩
    exact (lintegral_metDrift_left_le hG hη hr b (fun y => (le_abs_self _).trans (hC y))
      y).trans_lt ENNReal.ofReal_lt_top
  have hri : Integrable fun z => (smoothing r (y - z) * (η * density η b r z)) • b z := by
    refine integrable_smul_drift (hs.mul_bdd (c := η * C) (hc.const_mul η).aestronglyMeasurable
      (.of_forall fun z => ?_)) b
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (hC z) hη
  ext i
  rw [PiLp.smul_apply, apply_integral hi, residual, apply_integral hri, smul_eq_mul]
  have h1 : ∫ x, metDrift η b r x y i = ∫ x, resolventMean η b r
      (fun z => smoothing r (y - z) * b z i) x := by
    refine integral_congr_ae ?_
    filter_upwards [(hG2 _ hs).1] with x hx
    have h2 : Integrable (fun z => smoothing r (y - z) • b z) (resolventLaw η b r x) :=
      integrable_smul_drift hx b
    rw [metDrift, apply_integral h2]
    rfl
  rw [h1, (hG2 _ (hf i)).2.2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- The resolvent law of a shifted drift, from `Resolvent.Affine`. -/
theorem law_shift (hA : Resolvent.Affine.Stmt) (hr : 0 < r) (b : Drift) (z x : Plane) :
    resolventLaw η b r (x + z) = (resolventLaw η (Drift.shift z b) r x).map fun y => y + z := by
  have h := (hA η r 1 b (fun y => b (y + z)) (.refl ℝ Plane) z hr one_pos b.measurable_coe
    b.norm_value_le (by funext y; simp [add_comm]; rfl)).2 x
  simp only [one_smul, one_mul, div_one, LinearIsometryEquiv.coe_refl, id_eq] at h
  rw [resolventLaw_congr (Drift.shift_ae_eq b z), add_comm x z, h]
  simp only [add_comm z]

theorem metDrift_shift (hA : Resolvent.Affine.Stmt) (hr : 0 < r) (b : Drift) (z x y : Plane) :
    metDrift η (Drift.shift z b) r x y = metDrift η b r (x + z) (y + z) := by
  have hm : Measurable fun w : Plane => smoothing r (y + z - w) • b w :=
    ((measurable_smoothing r).comp (measurable_const.sub measurable_id)).smul b.measurable_coe
  rw [metDrift, metDrift, law_shift hA hr, integral_map (by fun_prop) hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [(ac_law _ x).ae_le (Drift.shift_ae_eq b z)] with w hw
  rw [hw, add_sub_add_right_eq_sub]

end CovFields

open CovFields in
/-- (5.6), §5.2. -/
theorem Covariance.Marginals.proof_of (hM : Model.Measurable.Stmt.{0}) (hL : Resolvent.Law.Stmt)
    (hA : Resolvent.Affine.Stmt) (hG : Gauge.Duality.Stmt) (hD : Gauge.Density.Stmt) :
    Covariance.Marginals.Stmt := by
  intro η r hη hr
  obtain ⟨C, hC, h⟩ := hD (η * r)
  refine ⟨measurable_metDrift hM hL hη hr, C, fun b => ?_⟩
  obtain ⟨hc, hb, -⟩ := h η r b hη hr le_rfl b.measurable_coe b.norm_value_le
  have hC0 : 0 < C := one_pos.trans_le hC
  exact ⟨fun x => ⟨lintegral_metDrift_le hM hL hη hr b x, integral_metDrift hM hL hη hr b x⟩,
    fun y => ⟨lintegral_metDrift_left_le hG hη hr b (fun y => (hb y).2) y,
      smul_integral_metDrift hM hL hG hη hr b hc (fun y => by
        rw [abs_of_nonneg ((inv_pos.2 hC0).le.trans (hb y).1)]; exact (hb y).2) y⟩,
    fun z x y => metDrift_shift hA hr b z x y⟩

end PlanarDrift
