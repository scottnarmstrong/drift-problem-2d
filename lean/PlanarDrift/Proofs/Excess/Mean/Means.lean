module

public import PlanarDrift.Statements.Excess.Mean
public import PlanarDrift.Statements.Model.Continuity
public import PlanarDrift.Proofs.Bg.Mean.Cells
public import PlanarDrift.Proofs.Model.SetupSpace

/-! Stationary means as integrals over the product of the law and the unit cell, and the bounds and
measurability of the fields of the gauge for each drift (§12.4). -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ExcMean

/-- Lebesgue measure on the unit cell. -/
noncomputable def cellMeasure : Measure Plane := volume.restrict unitCell

lemma cellMeasure_def : cellMeasure = volume.restrict unitCell := by
  rfl

instance : IsProbabilityMeasure cellMeasure := by
  constructor
  rw [cellMeasure_def, Measure.restrict_apply_univ]
  have h := BgMean.volume_real_unitCell
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] {μ : Measure Drift} [IsProbabilityMeasure μ]

lemma integrable_prod_of_bound {F : Drift → Plane → E}
    (hm : StronglyMeasurable (Function.uncurry F)) (C : ℝ) (hb : ∀ b x, ‖F b x‖ ≤ C)
    (ν : Measure Plane) [IsFiniteMeasure ν] :
    Integrable (Function.uncurry F) (μ.prod ν) :=
  Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun a => hb a.1 a.2)

lemma stationaryMean_eq_prod [NormedSpace ℝ E] {F : Drift → Plane → E}
    (h : Integrable (Function.uncurry F) (μ.prod cellMeasure)) :
    stationaryMean μ F = ∫ a, F a.1 a.2 ∂(μ.prod cellMeasure) := by
  rw [stationaryMean, ← cellMeasure_def]
  exact (integral_prod _ h).symm

/-- A nonnegative bounded field: the iterated lower integral is the stationary mean. -/
lemma lintegral_cell_eq_ofReal {F : Drift → Plane → ℝ}
    (hm : Measurable (Function.uncurry F)) (C : ℝ) (h0 : ∀ b x, 0 ≤ F b x)
    (hb : ∀ b x, F b x ≤ C) :
    ∫⁻ b, (∫⁻ x in unitCell, ENNReal.ofReal (F b x)) ∂μ =
      ENNReal.ofReal (stationaryMean μ F) := by
  have hi : Integrable (Function.uncurry F) (μ.prod cellMeasure) :=
    integrable_prod_of_bound hm.stronglyMeasurable C
      (fun b x => by rw [Real.norm_of_nonneg (h0 b x)]; exact hb b x) cellMeasure
  have h1 := ofReal_integral_eq_lintegral_ofReal (f := fun a : Drift × Plane => F a.1 a.2)
    (μ := μ.prod cellMeasure) hi (ae_of_all _ fun a => h0 a.1 a.2)
  rw [stationaryMean_eq_prod hi, h1,
    lintegral_prod _ (show Measurable fun a : Drift × Plane => ENNReal.ofReal (F a.1 a.2) from
      hm.ennreal_ofReal).aemeasurable]
  rfl

/-- The bounds of the gauge of a drift, at one length. -/
lemma gauge_bounds (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) {η r : ℝ} (hη : 0 ≤ η)
    (hr : 0 < r) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (b : Drift) (x : Plane),
      K⁻¹ ≤ density η b r x ∧ density η b r x ≤ K ∧ ‖residual η b r x‖ ≤ K ∧
        |stream η b r x| ≤ K := by
  obtain ⟨C₁, hC₁, h₁⟩ := hD (η * r)
  obtain ⟨C₂, h₂⟩ := hR (η * r)
  refine ⟨max C₁ (|C₂| * η + |C₂| * (η * r)), le_max_of_le_left hC₁, fun b x => ?_⟩
  have hbm := Drift.measurable_coe b
  have hbb := Drift.norm_value_le b
  obtain ⟨-, hρ, -⟩ := h₁ η r b hη hr le_rfl hbm hbb
  obtain ⟨-, he, -, hk, -⟩ := h₂ η r b hη hr le_rfl hbm hbb
  have hC₁0 : 0 < C₁ := by linarith
  have h3 : 0 ≤ |C₂| * (η * r) := by positivity
  have h4 : 0 ≤ |C₂| * η := by positivity
  refine ⟨?_, (hρ x).2.trans (le_max_left _ _), ?_, ?_⟩
  · exact (inv_anti₀ hC₁0 (le_max_left _ _)).trans (hρ x).1
  · refine (he x).1.trans (le_trans ?_ (le_max_right _ _))
    have := mul_le_mul_of_nonneg_right (le_abs_self C₂) hη
    linarith
  · refine (hk x).trans (le_trans ?_ (le_max_right _ _))
    have := mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity : 0 ≤ η * r)
    linarith

/-- The joint measurability of the fields of the gauge. -/
lemma gauge_measurable (hC : Model.Continuous.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) :
    (Measurable fun q : Drift × Plane => density η q.1 r q.2) ∧
    (Measurable fun q : Drift × Plane => residual η q.1 r q.2) ∧
    Measurable fun q : Drift × Plane => stream η q.1 r q.2 := by
  obtain ⟨h1, h2, h3, -⟩ := hC η r hη hr
  exact ⟨h1.measurable, h2.measurable, h3.measurable⟩

end ExcMean

end PlanarDrift
