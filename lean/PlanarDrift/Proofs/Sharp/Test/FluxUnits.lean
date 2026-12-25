module

public import PlanarDrift.Statements.Sharp.TestFlux
public import PlanarDrift.Proofs.Elliptic.GaugeNorms.Affine
public import PlanarDrift.Proofs.Bg.Spaces.Affine

/-! Proof of `Sharp.Test.FluxUnits` (the change of units used tacitly in Section 13, Lemma 13.1,
§13.1): the corrected flux defect does not depend on the unit of length. It is `CG.Affine` for
the quadratic form of the flux defect, and a change of variables in the two averages. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace FluxUnits

/-- The average of `f(a + S ·)` over a square is the average of `f` over the image square. -/
lemma average_rescale (a z : Plane) (S l : ℝ) (hS : 0 < S) (f : Plane → ℝ) :
    ⨍ x in openSquare z l, f (a + S • x) =
      ⨍ x in openSquare (a + S • z) (S * l), f x := by
  have hpre : (fun x : Plane => a + S • x) ⁻¹' openSquare (a + S • z) (S * l) =
      openSquare z l := by
    ext x
    simp only [openSquare, mem_preimage, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    refine forall_congr' fun i => ?_
    rw [show a i + S * x i - (a i + S * z i) = S * (x i - z i) by ring, abs_mul, abs_of_pos hS,
      mul_div_assoc, mul_lt_mul_iff_right₀ hS]
  have hms (w : Plane) (t : ℝ) : MeasurableSet (openSquare w t) :=
    (Norms.isOpen_openSquare w t).measurableSet
  have key : ∀ g : Plane → ℝ, ∫ x in openSquare z l, g (a + S • x) =
      |(S ^ 2)⁻¹| * ∫ x in openSquare (a + S • z) (S * l), g x := fun g => by
    rw [← integral_indicator (hms _ _), ← integral_indicator (hms _ _), ← hpre]
    have h1 := Measure.integral_comp_smul (volume : Measure Plane)
      (fun x => (openSquare (a + S • z) (S * l)).indicator g (a + x)) S
    rw [integral_add_left_eq_self (μ := (volume : Measure Plane))
      ((openSquare (a + S • z) (S * l)).indicator g) a] at h1
    rw [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at h1
    exact h1
  have h1 := key fun _ => 1
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [setAverage_eq, setAverage_eq, key, h1, smul_eq_mul, smul_eq_mul]
  have : |(S ^ 2)⁻¹| ≠ 0 := by positivity
  rw [mul_inv]
  field_simp

end FluxUnits

/-- **`Sharp.Test.FluxUnits`**. -/
theorem Sharp.Test.FluxUnits.proof : Sharp.Test.FluxUnits.Stmt := by
  intro a z S l σ ρ k hS hl
  have h := (CG.Affine.proof a z S l σ ρ k hS hl).1
  have h1 := FluxUnits.average_rescale a z S l hS fun x => ρ x - 1
  have h2 := FluxUnits.average_rescale a z S l hS k
  have h3 : fluxDefect (openSquare z l) (rescale a S ρ) (rescale a S k) σ =
      fluxDefect (openSquare (a + S • z) (S * l)) ρ k σ := by
    funext i j
    simp only [fluxDefect, h]
  unfold correctedFluxDefect
  rw [h3]
  simp only [rescale]
  rw [h1, h2]

end PlanarDrift
