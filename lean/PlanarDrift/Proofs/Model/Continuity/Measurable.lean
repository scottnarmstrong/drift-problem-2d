module

public import PlanarDrift.Statements.Model.Continuity
import PlanarDrift.Proofs.Model.KilledB.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Target `Model.Measurable` (`u.model.cont`, §1.8): the kernels of the resolvents are measurable
in the realization and the two points together. The terms of the two series are iterated integrals
of measurable functions; the sums, suprema and infima are countable. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ModelCont

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {b : Ω → Plane → Plane}

private theorem measurable_yukawa (h : Resolvent.Born.Stmt) {θ : ℝ} (hθ : 0 < θ) :
    Measurable (yukawa θ) := by
  have h1 := (h 0 θ 0 le_rfl hθ (by simpa using hθ.le) measurable_const (by simp)).1 0
  have h2 : Measurable fun x : Plane => (x, (0 : Plane)) := by fun_prop
  simpa [Function.uncurry, bornTerm, Function.comp_def] using h1.comp h2

private theorem measurable_gradient {f : Plane → ℝ} : Measurable (∇ f) :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

private theorem measurable_bornTerm (h : Resolvent.Born.Stmt) (hb : Measurable (Function.uncurry b))
    (η : ℝ) {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    Measurable fun q : Ω × Plane × Plane => bornTerm η (b q.1) θ n q.2.1 q.2.2 := by
  induction n with
  | zero => exact (measurable_yukawa h hθ).comp (by fun_prop)
  | succ n ih =>
    have h1 : Measurable fun q : (Ω × Plane × Plane) × Plane =>
        bornTerm η (b q.1.1) θ n q.1.2.1 q.2 *
          (η * ⟪b q.1.1 q.2, ∇ (yukawa θ) (q.2 - q.1.2.2)⟫) := by
      have h2 : Measurable fun q : (Ω × Plane × Plane) × Plane => (q.1.1, q.1.2.1, q.2) := by
        fun_prop
      have h3 : Measurable fun q : (Ω × Plane × Plane) × Plane => (q.1.1, q.2) := by fun_prop
      have h4 : Measurable fun q : (Ω × Plane × Plane) × Plane => q.2 - q.1.2.2 := by fun_prop
      have h5 : Measurable fun q : (Ω × Plane × Plane) × Plane =>
          ⟪b q.1.1 q.2, ∇ (yukawa θ) (q.2 - q.1.2.2)⟫ :=
        Measurable.inner (𝕜 := ℝ) (hb.comp h3) (measurable_gradient.comp h4)
      exact (ih.comp h2).mul (h5.const_mul η)
    exact (h1.stronglyMeasurable.integral_prod_right').measurable.neg

private theorem summable_bornTerm (h : Resolvent.Born.Stmt) {η θ : ℝ} {b : Plane → Plane}
    (hθ : 0 < θ) (hη : 16 * η ^ 2 ≤ θ) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (x y : Plane) :
    Summable fun n => bornTerm η b θ n x y := by
  rcases le_total 0 η with h0 | h0
  · exact ((h η θ b h0 hθ hη hb hb1).2.2.2 x y).1
  · have h1 := ((h (-η) θ (fun x => -b x) (by linarith) hθ (by simpa using hη) hb.neg
      (by simpa using hb1)).2.2.2 x y).1
    simpa only [KilledB.bornTerm_neg] using h1

private theorem measurable_bornDensity (h : Resolvent.Born.Stmt)
    (hb : Measurable (Function.uncurry b)) (hb1 : ∀ ω x, ‖b ω x‖ ≤ 1) {η θ : ℝ} (hθ : 0 < θ)
    (hη : 16 * η ^ 2 ≤ θ) :
    Measurable fun q : Ω × Plane × Plane => bornDensity η (b q.1) θ q.2.1 q.2.2 := by
  refine ENNReal.measurable_ofReal.comp (measurable_of_tendsto_metrizable
    (f := fun N (q : Ω × Plane × Plane) => ∑ n ∈ Finset.range N, bornTerm η (b q.1) θ n q.2.1 q.2.2)
    (fun N => Finset.measurable_sum _ fun n _ => measurable_bornTerm h hb η hθ n) ?_)
  exact tendsto_pi_nhds.2 fun q => (summable_bornTerm h hθ hη (hb.of_uncurry_left) (hb1 q.1)
    q.2.1 q.2.2).hasSum.tendsto_sum_nat

private theorem measurable_observedDensity (h : Resolvent.Born.Stmt)
    (hb : Measurable (Function.uncurry b)) (hb1 : ∀ ω x, ‖b ω x‖ ≤ 1) {η θ m : ℝ} (hθ : 0 < θ + m)
    (hη : 16 * η ^ 2 ≤ θ + m) (K : Set Plane) :
    Measurable fun q : Ω × Plane × Plane => observedDensity η (b q.1) θ m K q.2.1 q.2.2 := by
  have h0 := measurable_bornDensity h hb hb1 hθ hη
  refine Measurable.tsum fun k => ?_
  induction k with
  | zero => exact h0
  | succ k ih =>
    refine Measurable.const_mul ?_ _
    have h2 : Measurable fun q : (Ω × Plane × Plane) × Plane => (q.1.1, q.1.2.1, q.2) := by
      fun_prop
    have h3 : Measurable fun q : (Ω × Plane × Plane) × Plane => (q.1.1, q.2, q.1.2.2) := by
      fun_prop
    exact ((ih.comp h2).mul (h0.comp h3)).lintegral_prod_right'

end ModelCont

open ModelCont

theorem Model.Measurable.proof_of (h : Resolvent.Born.Stmt) : Model.Measurable.Stmt := by
  intro Ω _ b η θ hb hb1
  refine ⟨fun hθ => measurable_observedDensity h hb hb1 (by positivity) (by linarith) _,
    fun U _ hθ => ?_⟩
  refine Measurable.iSup fun n => Measurable.iInf fun m => Measurable.iInf fun hm => ?_
  refine measurable_observedDensity h hb hb1 hm ?_ _
  have h1 : 0 ≤ θ := hθ.elim le_of_lt fun h => h.1.ge
  have h2 : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

end PlanarDrift
