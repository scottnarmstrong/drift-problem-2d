module

public import PlanarDrift.Statements.Process.Resolvent
public import PlanarDrift.Statements.Model.Resolvent
public import PlanarDrift.Proofs.Bg.Kernels.YukawaBasic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import PlanarDrift.Proofs.Model.Resolvent.Base

/-! Target `Process.ResolventLawMeasurable` (§1.1, §1.4, rule M): the resolvent is
measurable in the realization and in the starting point. The two series of `Defs/Resolvent.lean`
are followed term by term, with the realization as a parameter. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

universe u

namespace ProcessLaw

variable {Ω : Type u} [MeasurableSpace Ω] {b : Ω → Plane → Plane}

private theorem measurable_gradient_yukawa (θ : ℝ) : Measurable (∇ (yukawa θ)) :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.measurable.comp (measurable_fderiv ℝ _)

/-- The terms of the first series are measurable in the realization and in both points. -/
theorem measurable_bornTerm (hb : Measurable (Function.uncurry b)) (η θ : ℝ) (n : ℕ) :
    Measurable fun p : Ω × Plane × Plane => bornTerm η (b p.1) θ n p.2.1 p.2.2 := by
  induction n with
  | zero => exact (Res.measurable_yukawa θ).comp (measurable_snd.fst.sub measurable_snd.snd)
  | succ n ih =>
    have h1 : Measurable fun q : (Ω × Plane × Plane) × Plane =>
        bornTerm η (b q.1.1) θ n q.1.2.1 q.2 :=
      ih.comp (g := fun p : Ω × Plane × Plane => bornTerm η (b p.1) θ n p.2.1 p.2.2)
        (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
    have h2 : Measurable fun q : (Ω × Plane × Plane) × Plane => b q.1.1 q.2 :=
      hb.comp (measurable_fst.fst.prodMk measurable_snd)
    have h3 : Measurable fun q : (Ω × Plane × Plane) × Plane =>
        ∇ (yukawa θ) (q.2 - q.1.2.2) :=
      (measurable_gradient_yukawa θ).comp (measurable_snd.sub measurable_fst.snd.snd)
    have h4 := h1.mul ((h2.inner h3).const_mul η)
    exact (h4.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg

/-- The kernel at the base length. -/
theorem measurable_bornDensity (hb : Measurable (Function.uncurry b)) (η θ : ℝ) :
    Measurable fun p : Ω × Plane × Plane => bornDensity η (b p.1) θ p.2.1 p.2.2 :=
  (Measurable.tsum fun n => measurable_bornTerm hb η θ n).ennreal_ofReal

/-- The terms of the second series. -/
theorem measurable_observedTerm (hb : Measurable (Function.uncurry b)) (η θ m : ℝ) (K : Set Plane)
    (k : ℕ) :
    Measurable fun p : Ω × Plane × Plane => observedTerm η (b p.1) θ m K k p.2.1 p.2.2 := by
  induction k with
  | zero => exact measurable_bornDensity hb η (θ + m)
  | succ k ih =>
    have h1 : Measurable fun q : (Ω × Plane × Plane) × Plane =>
        observedTerm η (b q.1.1) θ m K k q.1.2.1 q.2 :=
      ih.comp (g := fun p : Ω × Plane × Plane => observedTerm η (b p.1) θ m K k p.2.1 p.2.2)
        (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
    have h2 : Measurable fun q : (Ω × Plane × Plane) × Plane =>
        bornDensity η (b q.1.1) (θ + m) q.2 q.1.2.2 :=
      (measurable_bornDensity hb η (θ + m)).comp
        (g := fun p : Ω × Plane × Plane => bornDensity η (b p.1) (θ + m) p.2.1 p.2.2)
        (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd))
    exact ((h1.mul h2).lintegral_prod_right' (ν := volume.restrict K)).const_mul _

/-- The kernel of `(θ+𝓛)⁻¹` in the plane. -/
theorem measurable_greenDensity (hb : Measurable (Function.uncurry b)) (η θ : ℝ) :
    Measurable fun p : Ω × Plane × Plane => greenDensity η (b p.1) θ p.2.1 p.2.2 :=
  Measurable.tsum fun k => measurable_observedTerm hb η θ (16 * η ^ 2) univ k

end ProcessLaw

/-- The resolvent is jointly measurable in the realization and in the starting point. -/
theorem Process.ResolventLawMeasurable.proof : Process.ResolventLawMeasurable.Stmt.{u} := by
  intro Ω _ b η r hb _ _ _
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [resolventLaw, green, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]
  have h : Measurable fun q : (Ω × Plane) × Plane =>
      greenDensity η (b q.1.1) (r ^ 2)⁻¹ q.1.2 q.2 :=
    (ProcessLaw.measurable_greenDensity hb η (r ^ 2)⁻¹).comp
      (g := fun p : Ω × Plane × Plane => greenDensity η (b p.1) (r ^ 2)⁻¹ p.2.1 p.2.2)
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact (h.lintegral_prod_right' (ν := volume.restrict s)).const_mul _

end PlanarDrift
