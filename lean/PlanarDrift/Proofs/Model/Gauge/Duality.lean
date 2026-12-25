module

public import PlanarDrift.Proofs.Model.Gauge.Kernel
public import PlanarDrift.Statements.Model.Gauge

/-! Proof of `Gauge.Duality.Stmt` (`x.model.density`, §3.1, §5.2), from `Resolvent.Kernel`:
Tonelli's theorem for the kernel `lawKer`, and Fubini's theorem for integrable functions. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace GaugeLemmas

variable {η r : ℝ} {b : Plane → Plane}

theorem measurable_lawKer (h : Resolvent.Kernel.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) : Measurable (Function.uncurry (lawKer η b r)) := by
  obtain ⟨C, c, -, -, hK⟩ := exists_lawKer_weight h (η * r)
  exact (hK η r b hη hr le_rfl hb hb1).1

theorem lintegral_law (h : Resolvent.Kernel.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {f : Plane → ℝ≥0∞} (hf : AEMeasurable f)
    (x : Plane) : ∫⁻ y, f y ∂(resolventLaw η b r x) = ∫⁻ y, lawKer η b r x y * f y := by
  have hm := measurable_lawKer h hη hr hb hb1
  rw [resolventLaw_eq, lintegral_withDensity_eq_lintegral_mul₀ hm.of_uncurry_left.aemeasurable hf]
  rfl

theorem duality_lintegral (h : Resolvent.Kernel.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {f : Plane → ℝ≥0∞} (hf : AEMeasurable f) :
    ∫⁻ x, ∫⁻ y, f y ∂(resolventLaw η b r x) =
      ∫⁻ y, ENNReal.ofReal (density η b r y) * f y := by
  have hm := measurable_lawKer h hη hr hb hb1
  simp only [lintegral_law h hη hr hb hb1 hf]
  rw [lintegral_lintegral_swap (hm.aemeasurable.mul hf.comp_snd)]
  refine lintegral_congr fun y => ?_
  rw [lintegral_mul_const _ hm.of_uncurry_right, lintegral_lawKer h hη hr hb hb1]

/-- For almost every `y` the kernel is finite. -/
theorem ae_lawKer_lt_top (h : Resolvent.Kernel.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (x : Plane) :
    ∀ᵐ y, lawKer η b r x y < ∞ := by
  obtain ⟨C, c, -, hK⟩ := h (η * r)
  filter_upwards [Measure.ae_ne volume x] with y hy
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (((hK η r b hη hr le_rfl hb hb1).2 x y hy.symm).trans_lt ENNReal.ofReal_lt_top)

theorem resolventMean_eq (h : Resolvent.Kernel.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (f : Plane → ℝ) (x : Plane) :
    resolventMean η b r f x = ∫ y, (lawKer η b r x y).toReal * f y := by
  rw [resolventMean, resolventLaw_eq, integral_withDensity_eq_integral_toReal_smul
    (measurable_lawKer h hη hr hb hb1).of_uncurry_left (ae_lawKer_lt_top h hη hr hb hb1 x)]
  rfl

end GaugeLemmas

open GaugeLemmas in
theorem Gauge.Duality.proof_of (h : Resolvent.Kernel.Stmt) : Gauge.Duality.Stmt := by
  intro η r b hη hr hb hb1
  refine ⟨fun f hf => duality_lintegral h hη hr hb hb1 hf.aemeasurable, fun f hf => ?_⟩
  have hm := measurable_lawKer h hη hr hb hb1
  obtain ⟨C, hC, hρ⟩ := exists_density_le h (η * r)
  obtain ⟨-, hρC⟩ := hρ η r b hη hr le_rfl hb hb1
  have hfin : ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ∂(resolventLaw η b r x) < ∞ := by
    rw [duality_lintegral h hη hr hb hb1 hf.aestronglyMeasurable.enorm]
    refine (lintegral_mono (g := fun y => ENNReal.ofReal C * ‖f y‖ₑ) fun y => ?_).trans_lt ?_
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hρC y)) _
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2
  have hac (x : Plane) : resolventLaw η b r x ≪ volume := by
    rw [resolventLaw_eq]
    exact withDensity_absolutelyContinuous _ _
  set F : Plane × Plane → ℝ := fun q => (lawKer η b r q.1 q.2).toReal * f q.2 with hF
  have hFm : AEStronglyMeasurable F (volume.prod volume) :=
    hm.ennreal_toReal.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  have hFe (x : Plane) : ∫⁻ y, ‖F (x, y)‖ₑ = ∫⁻ y, ‖f y‖ₑ ∂(resolventLaw η b r x) := by
    rw [lintegral_law h hη hr hb hb1 hf.aestronglyMeasurable.enorm]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_lawKer_lt_top h hη hr hb hb1 x] with y hy
    rw [hF, enorm_mul, Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy.ne]
  have hFi : Integrable F (volume.prod volume) := by
    refine ⟨hFm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hFm.enorm]
    simpa only [hFe] using hfin
  have hme : resolventMean η b r f = fun x => ∫ y, F (x, y) :=
    funext fun x => resolventMean_eq h hη hr hb hb1 f x
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hFi.prod_right_ae, hFi.prod_right_ae] with x h1 _
    refine ⟨hf.aestronglyMeasurable.mono_ac (hac x), ?_⟩
    rw [HasFiniteIntegral, ← hFe]
    exact h1.2
  · rw [hme]
    exact hFi.integral_prod_left
  · rw [hme, integral_integral_swap (f := fun x y => F (x, y)) hFi]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [hF]
    rw [integral_mul_const]
    congr 1
    rw [integral_toReal hm.of_uncurry_right.aemeasurable]
    · rfl
    · refine ae_lt_top hm.of_uncurry_right ?_
      rw [lintegral_lawKer h hη hr hb hb1]
      exact ENNReal.ofReal_ne_top

end PlanarDrift
