module

public import PlanarDrift.Statements.Process.Particle
public import PlanarDrift.Statements.Model.Covariance
public import PlanarDrift.Statements.Model.Transfer
public import PlanarDrift.Proofs.Model.SetupResolvent
public import PlanarDrift.Proofs.Model.SetupSpace
public import PlanarDrift.Proofs.Process.Particle.Path

/-! Proof of `Process.Running.Stmt`
from the statements of part Model: the transfer to the space of drifts (`Drift.Law.Stmt`) and the
running quantities there (`Running.Stmt`). By `Process.ResolventFormula` the averages over the
particle are integrals of the resolvent, which depends on the class of the drift only. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarDrift

universe u

namespace Particle

variable {η r : ℝ}

/-- The resolvent on the space of drifts, as a kernel. -/
private noncomputable def driftKernel (hM : Process.ResolventLawMeasurable.Stmt.{0}) (hη : 0 < η)
    (hr : 0 < r) : Kernel (Drift × Plane) Plane :=
  ⟨fun q => resolventLaw η q.1 r q.2, hM Drift (fun b => b) η r Drift.measurable_value
    (fun b x => b.norm_value_le x) hη hr⟩

private theorem driftKernel_apply (hM : Process.ResolventLawMeasurable.Stmt.{0}) (hη : 0 < η)
    (hr : 0 < r) (q : Drift × Plane) : driftKernel hM hη hr q = resolventLaw η q.1 r q.2 := rfl

theorem absolutelyContinuous_resolventLaw (η r : ℝ) (β : Plane → Plane) (x : Plane) :
    resolventLaw η β r x ≪ volume :=
  Measure.AbsolutelyContinuous.smul_left (withDensity_absolutelyContinuous _ _) _

theorem resolventMean_congr {β β' : Plane → Plane} (h : β =ᵐ[volume] β') (η r : ℝ) (x : Plane) :
    resolventMean η β r β x = resolventMean η β' r β' x := by
  rw [resolventMean, resolventMean, resolventLaw_congr h]
  exact integral_congr_ae ((absolutelyContinuous_resolventLaw η r β' x).ae_le h)

private theorem measurable_mean (hR : Process.ResolventLaw.Stmt)
    (hM : Process.ResolventLawMeasurable.Stmt.{0}) (hη : 0 < η) (hr : 0 < r) (x : Plane) :
    Measurable fun b : Drift => resolventMean η b r b x := by
  have : IsMarkovKernel (driftKernel hM hη hr) := ⟨fun q =>
    ((hR η r q.1 hη hr q.1.measurable_coe q.1.norm_value_le).2.1 q.2).1⟩
  have h1 : StronglyMeasurable (Function.uncurry fun (q : Drift × Plane) (y : Plane) => q.1 y) :=
    (Drift.measurable_value.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)).stronglyMeasurable
  have h2 : StronglyMeasurable fun q : Drift × Plane => ∫ y, q.1 y ∂(driftKernel hM hη hr q) :=
    h1.integral_kernel_prod_right
  simp only [driftKernel_apply] at h2
  have h3 : Measurable fun b : Drift => (b, x) := measurable_prodMk_right
  have h4 := h2.measurable.comp h3
  simp only [Function.comp_def] at h4
  simp only [resolventMean]
  exact h4

private theorem measurable_second (hR : Process.ResolventLaw.Stmt)
    (hM : Process.ResolventLawMeasurable.Stmt.{0}) (hη : 0 < η) (hr : 0 < r) :
    Measurable fun b : Drift =>
      ∫⁻ x in unitCell, ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x) := by
  have : IsMarkovKernel (driftKernel hM hη hr) := ⟨fun q =>
    ((hR η r q.1 hη hr q.1.measurable_coe q.1.norm_value_le).2.1 q.2).1⟩
  have h1 : Measurable (Function.uncurry fun (q : Drift × Plane) (y : Plane) =>
      ‖y - q.2‖ₑ ^ 2) := by fun_prop
  have h2 : Measurable fun q : Drift × Plane =>
      ∫⁻ y, ‖y - q.2‖ₑ ^ 2 ∂(driftKernel hM hη hr q) := h1.lintegral_kernel_prod_right
  simp only [driftKernel_apply] at h2
  exact h2.lintegral_prod_right'

end Particle

open Particle in
theorem Process.Running.proof_of (hR : Process.ResolventLaw.Stmt)
    (hM : Process.ResolventLawMeasurable.Stmt.{0}) (hF : Process.ResolventFormula.Stmt)
    (hL : Drift.Law.Stmt.{u}) (hS : PlanarDrift.Running.Stmt) : Process.Running.Stmt.{u} := by
  intro Ω _ P _ b Q η r K hb hη hr hK
  obtain ⟨hm, hP, hlaw, -⟩ := hL Ω P b Q hb
  obtain ⟨hint, hmat, hpos, hdiff⟩ := hS (driftLaw P b) Q η r hlaw hη.le hr
  have hbω : ∀ ω, Measurable (b ω) := fun ω => hb.measurable.comp measurable_prodMk_left
  have hcl : ∀ ω, (Drift.ofField (b ω) : Plane → Plane) =ᵐ[volume] b ω := fun ω =>
    Drift.ofField_ae_eq (hbω ω).aestronglyMeasurable (.of_forall (hb.bound ω))
  have hform := fun ω x => hF η r (b ω) x (K (ω, x)) hη hr (hbω ω) (hb.bound ω) (hK ω x)
  have hpm : Measurable position := measurable_eval_uncurry.comp
    ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  -- the covariances on the two spaces agree
  have hV : ∀ ω x, timeAverage (K (ω, x)) r (b ω) =
      resolventMean η (Drift.ofField (b ω)) r (Drift.ofField (b ω)) x := fun ω x => by
    rw [(hform ω x).2 _ (hbω ω)]
    exact (resolventMean_congr (hcl ω) η r x).symm
  have hcov : ∀ (i j : Fin 2) (y z : Plane),
      cov[fun ω => timeAverage (K (ω, y)) r (b ω) i, fun ω => timeAverage (K (ω, z)) r (b ω) j; P] =
        cov[fun d : Drift => resolventMean η d r d y i, fun d : Drift => resolventMean η d r d z j;
          driftLaw P b] := by
    intro i j y z
    have hc : ∀ (x : Plane) (i : Fin 2),
        Measurable fun d : Drift => resolventMean η d r d x i := fun x i =>
      (by fun_prop : Measurable fun v : Plane => v i).comp (measurable_mean hR hM hη hr x)
    rw [driftLaw, covariance_map (hc y i).aestronglyMeasurable (hc z j).aestronglyMeasurable
      hm.aemeasurable]
    simp only [hV]
    rfl
  refine ⟨⟨hpos, ?_⟩, fun i j => ?_, fun i j => ?_⟩
  · have h1 : ∀ ω x, ∫⁻ q, ‖position q - x‖ₑ ^ 2 ∂(pathTimeLaw (K (ω, x)) r) =
        ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η (Drift.ofField (b ω)) r x) := fun ω x => by
      rw [resolventLaw_congr (hcl ω), ← (hform ω x).1, lintegral_map (by fun_prop) hpm]
    simp only [h1]
    rw [← hdiff, driftLaw, lintegral_map (measurable_second hR hM hη hr) hm]
  · simp only [hcov]
    exact hint i j
  · rw [← hmat i j]
    simp only [covIntegral, hcov]

end PlanarDrift
