module

public import PlanarDrift.Statements.Process.Variance
import PlanarDrift.Proofs.Flow.Variance.SquareObservablesBasic
import PlanarDrift.Proofs.Model.Drift.Sigma
import PlanarDrift.Proofs.Model.Resolvent.Poly
import PlanarDrift.Proofs.Model.SetupLaw
import PlanarDrift.Proofs.Process.Assembly
import PlanarDrift.Proofs.Process.Law.Resolvent
import PlanarDrift.Proofs.Process.Particle.ParticleLaw
import PlanarDrift.Proofs.Process.Particle.ResolventUnique

/-! Target `Process.Displacement` (§7.10 and (1.8)): the mean square of the mean
displacement and the mean variance of the particle in a random drift on any probability space are
the numbers `meanSquare` and `meanVariance` of the law of the drift on the space of drifts.

For one realization and one starting point, (1.8) (`Process.ResolventFormula`) turns the
law of `X_{T_r}` into the resolvent of the class of the field, and `Drift.Law` transfers the two
integrals to the space of drifts. The integrals are finite because the second moment of
`X_{T_r} - x` is bounded uniformly in the drift and the starting point
(`FlowUnits.secondMom_le`). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarDrift

universe u

namespace Displacement

open SquareObservables

/-- (1.8) for the particle, composed from the proofs of its ingredients. -/
private lemma resolventFormula : Process.ResolventFormula.Stmt := by
  have h : Process.ResolventLaw.Stmt :=
    Process.ResolventLaw.proof_of Resolvent.Law.proof Resolvent.Solves.proof Resolvent.Poly.proof
  exact Process.ResolventFormula.proof_of h Process.ParticleResolventLaw.proof
    (Process.ResolventLawUnique.proof_of h Bg.YukawaBasic.proof Bg.YukawaConv.proof)

variable {η r : ℝ}

/-- The squared mean displacement is measurable. -/
private lemma measurable_square (hη : 0 < η) (hr : 0 < r) :
    Measurable fun q : Drift × Plane =>
      ‖resolventMean η q.1 r (fun y => y) q.2 - q.2‖ₑ ^ 2 :=
  (((measurable_mean hη.le hr measurable_id).sub measurable_snd).enorm).pow_const 2

/-- The quenched variance is measurable. -/
private lemma measurable_variance (hη : 0 < η) (hr : 0 < r) :
    Measurable fun q : Drift × Plane =>
      ∫⁻ y, ‖y - resolventMean η q.1 r (fun y => y) q.2‖ₑ ^ 2 ∂(resolventLaw η q.1 r q.2) := by
  have h1 : Measurable (Function.uncurry fun (q : Drift × Plane) (y : Plane) =>
      ‖y - resolventMean η q.1 r (fun y => y) q.2‖ₑ ^ 2) :=
    ((measurable_snd.sub ((measurable_mean hη.le hr measurable_id).comp
      measurable_fst)).enorm).pow_const 2
  have := isMarkov_lawKernel hη.le hr
  exact h1.lintegral_kernel_prod_right (κ := lawKernel η hr)

private lemma sq_add_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  have h : a + b ≤ 2 * max a b := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc (a + b) ^ 2 ≤ (2 * max a b) ^ 2 := by gcongr
    _ = 4 * (max a b) ^ 2 := by rw [mul_pow]; norm_num
    _ ≤ _ := by
      gcongr
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact le_add_self
      · rw [max_eq_left h]; exact le_self_add

/-- The quenched variance is bounded by the bound of the second moment. -/
private lemma variance_le (hη : 0 ≤ η) (hr : 0 < r) (d : Drift) (x : Plane) {B : ℝ≥0∞}
    (hB : FlowUnits.secondMom η d r x ≤ B) :
    ∫⁻ y, ‖y - resolventMean η d r (fun y => y) x‖ₑ ^ 2 ∂(resolventLaw η d r x) ≤
      4 * (B + B) := by
  have := FlowUnits.isProb_law Resolvent.Law.proof hη hr d x
  calc _ ≤ ∫⁻ y, 4 * (‖y - x‖ₑ ^ 2 + B) ∂(resolventLaw η d r x) := by
        refine lintegral_mono fun y => ?_
        have : y - resolventMean η d r (fun y => y) x =
          (y - x) - (resolventMean η d r (fun y => y) x - x) := by abel
        rw [this]
        refine (pow_le_pow_left₀ zero_le (enorm_sub_le) 2).trans ((sq_add_le _ _).trans ?_)
        gcongr
        exact (square_le hη hr d x).trans hB
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ measurable_const,
          lintegral_const, measure_univ, mul_one]
        gcongr
        exact hB

end Displacement

open Displacement SquareObservables in
/-- **Target `Process.Displacement`** (§7.10): the mean square and the variance of the
particle are the numbers of the law of the drift. -/
theorem Process.Displacement.proof : Process.Displacement.Stmt.{u} := by
  intro Ω _ P _ b Q η r K hb hη hr hK
  obtain ⟨hm, hP, -, -⟩ := Drift.Law.proof_of Drift.Sigma.proof Ω P b Q hb
  have hbω : ∀ ω, Measurable (b ω) := fun ω => hb.measurable.comp measurable_prodMk_left
  have hcl : ∀ ω, (Drift.ofField (b ω) : Plane → Plane) =ᵐ[volume] b ω := fun ω =>
    Drift.ofField_ae_eq (hbω ω).aestronglyMeasurable (.of_forall (hb.bound ω))
  have hform := fun ω x =>
    resolventFormula η r (b ω) x (K (ω, x)) hη hr (hbω ω) (hb.bound ω) (hK ω x)
  have hpos : Measurable position := Particle.measurable_eval_uncurry.comp
    ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hlaw : ∀ ω x, (pathTimeLaw (K (ω, x)) r).map position =
      resolventLaw η (Drift.ofField (b ω)) r x := fun ω x => by
    rw [(hform ω x).1, resolventLaw_congr (hcl ω)]
  have hmean : ∀ ω x, timeAverage (K (ω, x)) r (fun y => y) =
      resolventMean η (Drift.ofField (b ω)) r (fun y => y) x := fun ω x => by
    rw [(hform ω x).2 _ measurable_id', resolventMean, resolventMean, resolventLaw_congr (hcl ω)]
  obtain ⟨A, hA⟩ := FlowUnits.secondMom_le Resolvent.Law.proof hη.le hr
  have : IsProbabilityMeasure (driftLaw P b) := hP
  refine ⟨⟨fun ω x => ?_, ENNReal.toReal_nonneg, ?_⟩, ENNReal.toReal_nonneg, ?_⟩
  · have h1 : Integrable (fun y : Plane => y) ((pathTimeLaw (K (ω, x)) r).map position) := by
      rw [hlaw]
      have := FlowUnits.isProb_law Resolvent.Law.proof hη.le hr (Drift.ofField (b ω)) x
      exact (FlowUnits.memLp_id Resolvent.Law.proof hη.le hr _ x).integrable one_le_two
    exact (integrable_map_measure (by fun_prop) hpos.aemeasurable).1 h1
  · have hfin := lintegral_cell_ne_top (μ := driftLaw P b) ENNReal.ofReal_ne_top
      fun d x => (square_le hη.le hr d x).trans (hA d x)
    rw [meanSquare, ENNReal.ofReal_toReal hfin, driftLaw,
      lintegral_map (measurable_square hη hr).lintegral_prod_right' hm]
    simp only [hmean]
  · have hfin := lintegral_cell_ne_top (μ := driftLaw P b)
      (B := 4 * (ENNReal.ofReal A + ENNReal.ofReal A)) (by finiteness)
      fun d x => variance_le hη.le hr d x (hA d x)
    rw [meanVariance, ENNReal.ofReal_toReal hfin, driftLaw,
      lintegral_map (measurable_variance hη hr).lintegral_prod_right' hm]
    simp only [hmean, ← hlaw]
    refine lintegral_congr fun ω => lintegral_congr fun x => ?_
    rw [lintegral_map (by fun_prop) hpos]

end PlanarDrift
