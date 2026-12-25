module

public import PlanarDrift.Proofs.Excess.Mean.Fields
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Excess.FieldsIntegrable`: the averages over a square of the fields of Step 2 are integrable
functions of the drift (§12.4). -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ExcMean

lemma volume_real_openSquare_pos (x : Plane) {l : ℝ} (hl : 0 < l) :
    0 < volume.real (openSquare x l) := by
  rw [Hoelder.volume_real_openSquare x hl.le]
  positivity

/-- The average over a square, as a function of the drift. -/
lemma integrable_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {F : Drift → Plane → E} (hF : Nice F)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (x : Plane) (l : ℝ) :
    Integrable (fun b => ⨍ y in openSquare x l, F b y) μ := by
  have := Spaces.isFiniteMeasure_openSquare x l
  obtain ⟨C, hC⟩ := hF.bdd
  have hi : Integrable (Function.uncurry F) (μ.prod (volume.restrict (openSquare x l))) :=
    hF.integrable _
  have h : Integrable (fun b => ∫ y in openSquare x l, F b y) μ := hi.integral_prod_left
  have e : (fun b => ⨍ y in openSquare x l, F b y) =
      fun b => (volume.real (openSquare x l))⁻¹ • ∫ y in openSquare x l, F b y :=
    funext fun b => setAverage_eq _ _ _
  rw [e]
  exact h.smul (volume.real (openSquare x l))⁻¹

/-- `(ξ/r)²` is a nice field. -/
lemma Fields.quot {η r : ℝ} {p : Plane} (h : Fields η r p) :
    Nice fun (b : Drift) x => (meanShift η b r p x / r) ^ 2 := by
  have e : (fun (b : Drift) x => (meanShift η b r p x / r) ^ 2) =
      fun (b : Drift) x => (meanShift η b r p x * r⁻¹) * (meanShift η b r p x * r⁻¹) := by
    funext b x; ring
  rw [e]
  exact (h.shift.mul (Nice.const _)).mul (h.shift.mul (Nice.const _))

/-- `ρ|∇Φ|²` is a nice field. -/
lemma Fields.energy {η r : ℝ} {p : Plane} (h : Fields η r p) :
    Nice fun (b : Drift) x => density η b r x * ‖positionGrad η b r p x‖ ^ 2 := by
  have e : (fun (b : Drift) x => density η b r x * ‖positionGrad η b r p x‖ ^ 2) =
      fun (b : Drift) x =>
        density η b r x * ⟪positionGrad η b r p x, positionGrad η b r p x⟫ := by
    funext b x; rw [real_inner_self_eq_norm_sq]
  rw [e]
  exact h.rho.mul (h.grad.inner h.grad)

/-- `𝐚∇Φ` is a nice field. -/
lemma Fields.fluxNice {η r : ℝ} {p : Plane} (h : Fields η r p) :
    Nice fun (b : Drift) x => flux (PlanarDrift.density η b r) (PlanarDrift.stream η b r)
      (positionGrad η b r p) x :=
  (h.rho.smul h.grad).sub (h.stream.smul h.grad.rot)

end ExcMean

open ExcMean

theorem Excess.FieldsIntegrable.proof : Excess.FieldsIntegrable.Stmt := by
  have hreg : Excess.MeanShiftRegular.Stmt :=
    Excess.MeanShiftRegular.proof
  have hC : Model.Continuous.Stmt :=
    continuous_fields_drift
  intro μ _ η r hη hr p x l _
  have h := fields hreg hC hη hr p
  exact ⟨integrable_average h.fluxNice μ x l, integrable_average h.grad μ x l,
    integrable_average (h.shift.smul h.res) μ x l,
    integrable_average (h.rho.sub (Nice.const 1)) μ x l,
    integrable_average h.stream μ x l, integrable_average h.energy μ x l,
    integrable_average h.quot μ x l⟩

end PlanarDrift
