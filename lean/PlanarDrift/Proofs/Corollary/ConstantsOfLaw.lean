module

public import PlanarDrift.Proofs.Model.SetupTransfer
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Process

/-! The constants of Theorems A and B depend only on the law of the drift (§1.2, §1.4;
`docs/theorems.md`, row 4).

The main theorems choose `η₀`, `ahom` and the constants after the probability space and the field.
Here they are chosen after `Q` and the law `driftLaw P b` on the space of drifts, for all
probability spaces and all fields with this law. The constant of (1.3) also depends on `U` and
`ε`. -/

@[expose] public section

open MeasureTheory Set

namespace PlanarDrift

universe u

/-- `HomogenizesTo` with the constant `C U ε` written out. -/
def HomogenizesWith {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (b : Ω → Plane → Plane)
    (η₀ : ℝ) (ahom : ℝ → ℝ) (C : Set Plane → ℝ → ℝ) : Prop :=
  (∀ η ∈ Ioc 0 η₀, ahom η ∈ Icc (3 / 4) (4 / 3)) ∧
  ∀ U, IsLipschitzDomain U → ∀ ε : ℝ, 0 < ε → ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 2 ≤ R →
    (∀ ω f Df h Dh D2h, IsH1 U f Df → IsH2 U h Dh D2h →
      UniquelySolvable U 1 (fun x => (η * R) • b ω (R • x)) f h ∧
      UniquelySolvable U (ahom η) 0 f h) ∧
    ∃ G : Set Ω, MeasurableSet[fieldSigma b univ] G ∧ ENNReal.ofReal (1 - ε) ≤ P G ∧
      ∀ ω ∈ G, ∀ f Df h Dh D2h, IsH1 U f Df → IsH2 U h Dh D2h → ∀ uR ubar,
        SolvesDirichlet U 1 (fun x => (η * R) • b ω (R • x)) f h uR →
        SolvesDirichlet U (ahom η) 0 f h ubar →
        eLpNorm (fun x => uR x - ubar x) 2 (volume.restrict U) ≤
          ENNReal.ofReal (C U ε * Real.log R ^ (-(1 / 2) : ℝ)) *
            (h1Norm U f Df + h2Norm U h Dh D2h)

/-- Theorems A and B with constants which depend only on `Q` and the law `μ` of the drift. -/
def ConstantsOfLaw : Prop :=
  ∀ (μ : Measure Drift) (Q : ℝ), ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ (ahom : ℝ → ℝ) (C : Set Plane → ℝ → ℝ)
    (C' : ℝ), ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane), IsRandomDrift P b Q → driftLaw P b = μ →
    HomogenizesWith P b η₀ ahom C ∧ ∀ η ∈ Ioc 0 η₀, FlowsTo P b Q η C' (ahom η)

theorem HomogenizesWith.homogenizesTo {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Ω → Plane → Plane} {η₀ : ℝ} {ahom : ℝ → ℝ} {C : Set Plane → ℝ → ℝ}
    (h : HomogenizesWith P b η₀ ahom C) : HomogenizesTo P b η₀ ahom :=
  ⟨h.1, fun U hU ε hε => ⟨C U ε, h.2 U hU ε hε⟩⟩

/-- The constant of the estimate (1.3) comes from the space of drifts. -/
theorem exists_homogenizesWith {μ : Measure Drift} {Q η₀ : ℝ} {ahom : ℝ → ℝ}
    (h : HomogenizesOn μ η₀ ahom) : ∃ C : Set Plane → ℝ → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (b : Ω → Plane → Plane), IsRandomDrift P b Q →
      driftLaw P b = μ → HomogenizesWith P b η₀ ahom C := by
  classical
  choose C hC using h.2
  refine ⟨fun U ε => if hU : IsLipschitzDomain U ∧ 0 < ε then C U hU.1 ε hU.2 else 0,
    fun Ω _ P _ b hb hμ => ⟨h.1, fun U hU ε hε η hη R hR => ?_⟩⟩
  subst hμ
  refine ⟨((homogenizesTo_of Drift.Law.proof Killed.Data.proof hb h).2 U hU ε hε).choose_spec
    η hη R hR |>.1, ?_⟩
  obtain ⟨hm, -, -, hσ⟩ := Drift.Law.proof Ω P b Q hb
  obtain ⟨G, hG, hG1, hG2⟩ := hC U hU ε hε η hη R hR
  refine ⟨(fun ω => Drift.ofField (b ω)) ⁻¹' G, ?_, ?_, ?_⟩
  · rw [hσ univ isOpen_univ, Drift.sigma_univ]
    exact ⟨G, hG, rfl⟩
  · rwa [driftLaw, Measure.map_apply hm hG] at hG1
  · intro ω hω f Df h' Dh D2h hf hh uR ubar h1 h2
    beta_reduce
    rw [dite_eq_left ⟨hU, hε⟩]
    refine hG2 _ hω f Df h' Dh D2h hf hh uR ubar (solvesDirichlet_congr ?_ h1) h2
    have hR0 : R ≠ 0 := by linarith
    exact (((Measure.quasiMeasurePreserving_smul volume hR0).ae_eq_comp
      (ofField_ae_eq_of_drift hb ω)).fun_comp fun v => (η * R) • v).symm

/-- **The constants depend only on the law**, from Theorem B on the space of drifts. -/
theorem constantsOfLaw_of (hB : Drift.TheoremB.Stmt) : ConstantsOfLaw.{u} := by
  intro μ Q
  by_cases hμ : IsProbabilityMeasure μ ∧ IsDriftLaw μ Q
  · obtain ⟨hP, hD⟩ := hμ
    obtain ⟨η₀, h0, ahom, h, C', hC'⟩ := hB μ Q hD
    obtain ⟨C, hC⟩ := exists_homogenizesWith (Q := Q) h
    refine ⟨η₀, h0, ahom, C, C', fun Ω _ P _ b hb hl => ⟨hC Ω P b hb hl, fun η hη => ?_⟩⟩
    subst hl
    exact Process.flowsTo_of Process.ParticleKernel.proof Process.Running.proof hb hη.1
      (hC' η hη).diffusivity (hC' η hη).second (hC' η hη).coupling (hC' η hη).asymptotics
      (hC' η hη).limit
  · refine ⟨1, one_pos, fun _ => 1, fun _ _ => 0, 0, fun Ω _ P _ b hb hl => (hμ ?_).elim⟩
    subst hl
    exact ⟨(Drift.Law.proof Ω P b Q hb).2.1, (Drift.Law.proof Ω P b Q hb).2.2.1⟩

end PlanarDrift
