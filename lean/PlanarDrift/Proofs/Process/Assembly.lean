module

public import PlanarDrift.Statements.Process.Particle

/-! The assembly of the statements on the particle (`u.model.particle.exist`,
`u.model.particle.unique`, `u.model.particle.running`), and the step from the numbers on the space
of drifts to the statement of Theorem B. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace PlanarDrift

universe u

/-- The transition probabilities, from the resolvents. -/
theorem Process.TransitionFamily.proof_of (hR : Process.ResolventLaw.Stmt)
    (hM : Process.ResolventLawMeasurable.Stmt.{u}) (hC : Process.ResolventC0.Stmt)
    (hY : Bg.C0Resolvent.Stmt.{u}) : Process.TransitionFamily.Stmt.{u} := by
  classical
  intro Ω _ b η hb hb1 hη
  have hbω : ∀ ω, Measurable (b ω) := fun ω => hb.comp measurable_prodMk_left
  let R : ℝ → Kernel (Ω × Plane) Plane := fun r =>
    if hr : 0 < r then ⟨fun q => resolventLaw η (b q.1) r q.2, hM Ω b η r hb hb1 hη hr⟩ else 0
  have hRa : ∀ r, 0 < r → ∀ ω x, R r (ω, x) = resolventLaw η (b ω) r x := by
    intro r hr ω x
    simp only [R, dite_eq_left hr]
    rfl
  have h1 := fun ω r hr => hR η r (b ω) hη hr (hbω ω) (hb1 ω)
  have h2 := fun ω => hC η (b ω) hη (hbω ω) (hb1 ω)
  obtain ⟨T, hT, hL, hT0, hTc⟩ := hY Ω R
    (fun r hr => ⟨fun q => by rw [← Prod.mk.eta (p := q), hRa r hr]; exact ((h1 _ r hr).2.1 _).1⟩)
    (fun r s hs hsr ω x => by
      simp only [hRa r (hs.trans_le hsr), hRa s hs]
      exact (h2 ω).1 r s hs hsr x)
    (fun r hr ω f => by
      simp only [hRa r hr]
      exact ⟨(h1 ω r hr).2.2 f, (h2 ω).2.1 r hr f⟩)
    (fun ω f u hu => by
      filter_upwards [(h2 ω).2.2 f u hu, self_mem_nhdsWithin] with r h hr x
      simpa only [hRa r hr] using h x)
  exact ⟨T, hT, fun r hr ω x => by rw [← hRa r hr]; exact hL r hr ω x, hT0, hTc⟩

/-- Existence and uniqueness of the particle for every bounded Borel drift and every starting
point, with one kernel for all realizations. -/
theorem Process.ParticleKernel.proof_of (hR : Process.ResolventLaw.Stmt)
    (hT : Process.TransitionFamily.Stmt.{u}) (hD : Process.Dynkin.Stmt.{u})
    (hMo : Process.Moments.Stmt.{u}) (hP : Bg.PathKernel.Stmt.{u})
    (hMa : Process.MartingaleOfMarkov.Stmt.{u}) (hU : Process.ParticleUnique.Stmt) :
    Process.ParticleKernel.Stmt.{u} := by
  intro Ω _ b η hb hb1 hη
  have hbω : ∀ ω, Measurable (b ω) := fun ω => hb.comp measurable_prodMk_left
  obtain ⟨T, hTf, hL, hT0, hTc⟩ := hT Ω b η hb hb1 hη
  have hG : HasGenerator η b T := hD Ω b η T hb hb1 hTf
    (fun r hr ω x => by rw [← hL r hr ω x]; exact ((hR η r (b ω) hη hr (hbω ω) (hb1 ω)).2.1 x).2)
    hTc
  obtain ⟨M, hM⟩ := hMo Ω b η T hb hb1 hTf hG
  obtain ⟨K, hK, hK0, hKm⟩ := hP Ω T hTf hT0 fun ω => ⟨M, hM ω⟩
  have hI := hMa Ω b η T K hb hb1 hTf hG hK hK0 hKm
  exact ⟨K, fun ω x => ⟨hI ω x, fun Px hPx => hU η (b ω) x _ _ hη (hbω ω) (hb1 ω) hPx (hI ω x)⟩⟩

/-- (1.8) for the particle, from the uniqueness of the resolvent. -/
theorem Process.ResolventFormula.proof_of (hR : Process.ResolventLaw.Stmt)
    (hP : Process.ParticleResolventLaw.Stmt) (hU : Process.ResolventLawUnique.Stmt) :
    Process.ResolventFormula.Stmt := by
  intro η r β x Px hη hr hβ hβ1 hPx
  have hmap : (pathTimeLaw Px r).map position = resolventLaw η β r x :=
    hU η r β _ _ _ hη hr hβ hβ1 inferInstance (hP η r β x Px hr hβ hβ1 hPx)
      ((hR η r β hη hr hβ hβ1).2.1 x).2
  have hpos : Measurable position := by
    have h : Continuous fun q : Path × ℝ≥0 => q.1 q.2 := ContinuousEval.continuous_eval
    exact h.measurable.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))
  refine ⟨hmap, fun f hf => ?_⟩
  rw [resolventMean, ← hmap, integral_map hpos.aemeasurable hf.aestronglyMeasurable]
  rfl

/-- The step to Theorem B: bounds for the numbers of the law of `b` on the space of drifts give the
statement on the particle, for one `η`. -/
theorem Process.flowsTo_of (hK : Process.ParticleKernel.Stmt.{u}) (hR : Process.Running.Stmt.{u})
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Ω → Plane → Plane} {Q η C ahom : ℝ} (hb : IsRandomDrift P b Q) (hη : 0 < η)
    (h1 : ∀ r, 1 ≤ r → |runningDiffusivity (driftLaw P b) η r - ahom| ≤ C * coupling η Q r)
    (h1' : ∀ r, 1 ≤ r → coupling η Q r ^ (-(1 / 16) : ℝ) ≤ r →
      |runningDiffusivity (driftLaw P b) η r - ahom - 2 * ahom * coupling η Q r| ≤
        C * coupling η Q r ^ (11 / 10 : ℝ))
    (h2 : ∀ r, 1 ≤ r → |runningCoupling (driftLaw P b) η r / coupling η Q r - 1| ≤
      C * coupling η Q r ^ (1 / 10 : ℝ))
    (h3 : Tendsto (fun r => runningCoupling (driftLaw P b) η r * Real.log r) atTop (𝓝 1))
    (h4 : Tendsto (fun r => (runningDiffusivity (driftLaw P b) η r - ahom) * Real.log r) atTop
      (𝓝 (2 * ahom))) :
    FlowsTo P b Q η C ahom := by
  obtain ⟨K, hKp⟩ := hK Ω b η hb.measurable hb.bound hη
  have hc : ∀ r, 1 ≤ r → coupling η Q r = idealCoupling (η ^ 2 * Q / (4 * Real.pi)) r :=
    fun r hr => by rw [coupling, max_eq_right hr]
  refine ⟨K, hKp, runningDiffusivity (driftLaw P b) η, runningStrength (driftLaw P b) η,
    fun r hr => ?_, h3, h4⟩
  have h := hR Ω P b Q η r K hb hη (zero_lt_one.trans_le hr) fun ω x => (hKp ω x).1
  exact ⟨h.1, h.2, hc r hr ▸ h1 r hr, hc r hr ▸ h2 r hr, hc r hr ▸ h1' r hr⟩

end PlanarDrift
