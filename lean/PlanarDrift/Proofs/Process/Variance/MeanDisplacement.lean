module

public import PlanarDrift.Statements.Process.Variance
public import PlanarDrift.Proofs.Excess.AssemblyTheorems
public import PlanarDrift.Proofs.Model.SetupTransfer

/-! Assembly of `MeanDisplacement.Stmt`, Proposition 7.14 (§7.10) for the particle, with
the number `ahom` of Theorem B. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace PlanarDrift

universe u

/-- The limit of `ā_r`, from the rate. -/
private lemma tendsto_diffusivity {μ : Measure Drift} {Q η C ahom : ℝ}
    (h : RunsTo μ Q η C ahom) : Tendsto (runningDiffusivity μ η) atTop (𝓝 ahom) := by
  have h1 := h.limit
  have h2 : Tendsto (fun r : ℝ => (Real.log r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h3 := (h1.mul h2).add_const ahom
  rw [mul_zero, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with r hr
  have := (Real.log_pos hr).ne'
  field_simp
  ring

/-- `RunsTo` with a larger constant. -/
private lemma runsTo_mono {μ : Measure Drift} {Q η C C' ahom : ℝ} (hη : 0 < η) (hQ : 0 < Q)
    (hC : C ≤ C') (h : RunsTo μ Q η C ahom) : RunsTo μ Q η C' ahom where
  diffusivity r hr := (h.diffusivity r hr).trans
    (mul_le_mul_of_nonneg_right hC (coupling_pos hη hQ r).le)
  second r hr hr' := (h.second r hr hr').trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (coupling_pos hη hQ r).le _))
  coupling r hr := (h.coupling r hr).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (coupling_pos hη hQ r).le _))
  asymptotics := h.asymptotics
  limit := h.limit

/-- The statement on the particle, from that on the law of the drift, for one `η`. -/
theorem spreadsTo_of (hX : Process.Displacement.Stmt.{u}) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {b : Ω → Plane → Plane} {Q η C C' ahom : ℝ}
    (hb : IsRandomDrift P b Q) (hη : 0 < η) (hQ : 0 < Q) (hC : C ≤ C')
    (h : SpreadsOn (driftLaw P b) Q η C ahom) : SpreadsTo P b Q η C' ahom := by
  intro K hK r hr hr'
  have hc : coupling η Q r = idealCoupling (η ^ 2 * Q / (4 * Real.pi)) r := by
    rw [coupling, max_eq_right hr]
  have hmv := hX Ω P b Q η r K hb hη (zero_lt_one.trans_le hr) hK
  have g0 := coupling_pos hη hQ r
  have hg : C * coupling η Q r ^ (11 / 10 : ℝ) * r ^ 2 ≤
      C' * coupling η Q r ^ (11 / 10 : ℝ) * r ^ 2 := by gcongr
  rw [← hc] at hr' ⊢
  have h' := h r hr hr'
  obtain ⟨h1, h2⟩ := h'
  exact ⟨_, _, hmv.1, hmv.2, h1.trans hg, h2.trans hg⟩

/-- **Proposition 7.14** for the particle. -/
theorem MeanDisplacement.proof_of (hV : Flow.Variance.Stmt) (hX : Process.Displacement.Stmt.{u})
    (hLim : Drift.Limit.Stmt) (hB : Drift.TheoremB.Stmt) (hL : Drift.Law.Stmt.{u})
    (hD : Killed.Data.Stmt) (hK : Process.ParticleKernel.Stmt.{u})
    (hR : Process.Running.Stmt.{u}) : MeanDisplacement.Stmt.{u} := by
  intro Ω _ P _ b Q hb
  have hP := (hL Ω P b Q hb).2.1
  have hμ := (hL Ω P b Q hb).2.2.1
  have hQ := hμ.nondegenerate
  obtain ⟨η₁, hη₁, ahom, hom, C₁, h1⟩ := hB (driftLaw P b) Q hμ
  obtain ⟨Cst, _, P₂, hCst, -, h2⟩ := hLim (driftLaw P b) Q hμ
  obtain ⟨C₃, P₃, h3⟩ := hV (driftLaw P b) Q hμ
  obtain ⟨η₂, hη₂, h2⟩ := h2 (max P₂ P₃) (le_max_left _ _)
  obtain ⟨η₃, hη₃, h3⟩ := h3 Cst (max P₂ P₃) hCst (le_max_right _ _)
  have hsub {η : ℝ} (hη : η ∈ Ioc 0 (min η₁ (min η₂ η₃))) :
      η ∈ Ioc 0 η₁ ∧ η ∈ Ioc 0 η₂ ∧ η ∈ Ioc 0 η₃ := by
    obtain ⟨h0, h⟩ := hη
    simp only [le_min_iff] at h
    exact ⟨⟨h0, h.1⟩, ⟨h0, h.2.1⟩, ⟨h0, h.2.2⟩⟩
  have hom' : HomogenizesOn (driftLaw P b) (min η₁ (min η₂ η₃)) ahom := by
    refine ⟨fun η hη => hom.1 η (hsub hη).1, fun U hU ε hε => ?_⟩
    obtain ⟨C, hC⟩ := hom.2 U hU ε hε
    exact ⟨C, fun η hη => hC η (hsub hη).1⟩
  refine ⟨min η₁ (min η₂ η₃), by positivity, ahom, homogenizesTo_of hL hD hb hom', max C₁ C₃,
    fun η hη => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hsub hη
  have run := runsTo_mono hη.1 hQ (le_max_left C₁ C₃) (h1 η e1)
  exact ⟨Process.flowsTo_of hK hR hb hη.1 run.diffusivity run.second run.coupling run.asymptotics
      run.limit,
    spreadsTo_of hX hb hη.1 hQ (le_max_right C₁ C₃)
      (h3 η e3 (h2 η e2).1 _ (tendsto_diffusivity run))⟩

end PlanarDrift
