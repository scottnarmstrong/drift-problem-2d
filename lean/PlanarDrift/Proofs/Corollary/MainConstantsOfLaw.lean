module

public import PlanarDrift.Proofs.Corollary.ConstantsOfLaw
public import PlanarDrift.Proofs.Model.Drift.Sigma
public import PlanarDrift.Proofs.Model.KilledData.Data
public import PlanarDrift.Proofs.Model.MainTransfer
public import PlanarDrift.Statements.MainTheorems

/-! The constants of Theorems A, B, C and of the estimate (1.3) depend only on the law of the
drift (§1.2, §1.4; `docs/theorems.md`, row 4).

`MainTheorems` chooses `η₀`, `ahom`, the random length and the constants after the
probability space and the field. Here they are chosen after `Q` and the law `driftLaw P b` on the
space of drifts, for all probability spaces and all fields with this law. The random length is a
function of the drift, `X η [b ω]`. The constant of Theorem A also depends on `U`, the constant of
(1.3) on `U` and `ε`. The eigenvalue of Theorem C depends on `U` only and is not a choice.

The statement `ConstantsOfLaw` for Theorem B and (1.3) is in `ConstantsOfLaw.lean`; the passage
from the space of drifts is that of `Proofs/Model/MainTransfer.lean`. -/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal Gradient

namespace PlanarDrift

universe u

/-- `HomogenizesAbove` (Theorem A, §1.2) with the constant `C U` written out. -/
def HomogenizesAboveWith {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (b : Ω → Plane → Plane)
    (η₀ C₀ : ℝ) (ahom : ℝ → ℝ) (X : ℝ → Ω → ℝ≥0∞) (C : Set Plane → ℝ) : Prop :=
  (∀ η ∈ Ioc 0 η₀, ahom η ∈ Icc (3 / 4) (4 / 3) ∧
    Measurable[fieldSigma b univ] (X η) ∧ (∀ ω, 4 ≤ X η ω) ∧
    ∀ R : ℝ, 4 ≤ R → P {ω | ENNReal.ofReal R < X η ω} ≤ ENNReal.ofReal (C₀ / Real.log R ^ 100)) ∧
  ∀ U, IsLipschitzDomain U → ∀ η ∈ Ioc 0 η₀, ∀ ω, ∀ R : ℝ, X η ω ≤ ENNReal.ofReal R →
    ∀ f Df h Dh D2h, IsH1 U f Df → IsH2 U h Dh D2h →
      UniquelySolvable U 1 (fun x => (η * R) • b ω (R • x)) f h ∧
      UniquelySolvable U (ahom η) 0 f h ∧
      ∀ uR ubar, SolvesDirichlet U 1 (fun x => (η * R) • b ω (R • x)) f h uR →
        SolvesDirichlet U (ahom η) 0 f h ubar →
        eLpNorm (fun x => uR x - ubar x) 2 (volume.restrict U) ≤
          ENNReal.ofReal (C U * √(Real.log (Real.log R) / Real.log R)) *
            (h1Norm U f Df + h2Norm U h Dh D2h)

/-- Theorems A, B, C and the estimate (1.3) with one `η₀`, one `ahom`, one random length and
constants which depend only on `Q` and the law `μ` of the drift (§1.2, §1.4).
The random length on the probability space is `ω ↦ X η [b ω]`. -/
def MainConstantsOfLaw : Prop :=
  ∀ (μ : Measure Drift) (Q : ℝ), ∃ η₀ C₀ : ℝ, 0 < η₀ ∧ ∃ (ahom : ℝ → ℝ) (X : ℝ → Drift → ℝ≥0∞)
    (C : Set Plane → ℝ) (C' : Set Plane → ℝ → ℝ) (C'' : ℝ),
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane), IsRandomDrift P b Q → driftLaw P b = μ →
    HomogenizesAboveWith P b η₀ C₀ ahom (fun η ω => X η (Drift.ofField (b ω))) C ∧
    HomogenizesWith P b η₀ ahom C' ∧
    (∀ η ∈ Ioc 0 η₀, FlowsTo P b Q η C'' (ahom η)) ∧ SharpRate P b η₀

/-- With its constant written out, Theorem A is as before. -/
theorem HomogenizesAboveWith.homogenizesAbove {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Ω → Plane → Plane} {η₀ C₀ : ℝ} {ahom : ℝ → ℝ} {X : ℝ → Ω → ℝ≥0∞} {C : Set Plane → ℝ}
    (h : HomogenizesAboveWith P b η₀ C₀ ahom X C) : HomogenizesAbove P b η₀ C₀ ahom X :=
  ⟨h.1, fun U hU => ⟨C U, h.2 U hU⟩⟩

/-! ### The clauses of Theorem A from the space of drifts -/

/-- The constant of Theorem A comes from the space of drifts. -/
private theorem exists_homogenizesAboveWith {μ : Measure Drift} {Q η₀ C₀ : ℝ} {ahom : ℝ → ℝ}
    {X : ℝ → Drift → ℝ≥0∞} (h : HomogenizesAboveOn μ η₀ C₀ ahom X) :
    ∃ C : Set Plane → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (b : Ω → Plane → Plane), IsRandomDrift P b Q → driftLaw P b = μ →
      HomogenizesAboveWith P b η₀ C₀ ahom (fun η ω => X η (Drift.ofField (b ω))) C := by
  classical
  choose C hC using h.2
  refine ⟨fun U => if hU : IsLipschitzDomain U then C U hU else 0,
    fun Ω _ P _ b hb hμ => ?_⟩
  subst hμ
  obtain ⟨hm, -, -, hσ⟩ := Drift.Law.proof_of Drift.Sigma.proof Ω P b Q hb
  refine ⟨fun η hη => ?_, fun U hU η hη ω R hR f Df h' Dh D2h hf hh => ?_⟩
  · obtain ⟨hahom, hXm, hX4, htail⟩ := h.1 η hη
    refine ⟨hahom, ?_, fun ω => hX4 _, fun R hR => ?_⟩
    · rw [hσ univ isOpen_univ, Drift.sigma_univ]
      exact hXm.comp (comap_measurable _)
    · have h1 := htail R hR
      rw [driftLaw, Measure.map_apply hm (measurableSet_lt measurable_const hXm)] at h1
      exact h1
  · obtain ⟨hahom, -, hX4, -⟩ := h.1 η hη
    have h4 : (4 : ℝ≥0∞) ≤ ENNReal.ofReal R := (hX4 _).trans hR
    have hR4 : (4 : ℝ) ≤ R := ENNReal.ofNat_le_ofReal.1 h4
    have hR0 : R ≠ 0 := by linarith
    refine ⟨?_, ?_, fun uR ubar h1 h2 => ?_⟩
    · exact uniquelySolvable_of Killed.Data.proof hU.isOpen hU.isBounded one_pos
        (b := fun x => b ω (R • x))
        ((hb.measurable.comp measurable_prodMk_left).comp (measurable_const_smul R))
        (fun x => hb.bound ω _) hf.memLp hh.isH1
    · have h0 : 0 < ahom η := lt_of_lt_of_le (by norm_num) hahom.1
      have := uniquelySolvable_of Killed.Data.proof hU.isOpen hU.isBounded h0 (b := 0) (β := 0)
        measurable_zero (fun x => by simp) hf.memLp hh.isH1
      simp only [zero_smul] at this
      exact this
    · beta_reduce
      rw [dite_eq_left hU]
      exact hC U hU η hη _ R hR f Df h' Dh D2h hf hh uR ubar
        (solvesDirichlet_congr (MainTransfer.field_ae_eq hb ω _ hR0) h1) h2

/-- **The constants of all main theorems depend only on the law**, from the main theorems on the
space of drifts and the two facts on the particle (§1.2, §1.4). -/
theorem mainConstantsOfLaw_of (h : Drift.MainTheorems.Stmt)
    (hK : Process.ParticleKernel.Stmt.{u}) (hR : Process.Running.Stmt.{u}) :
    MainConstantsOfLaw.{u} := by
  intro μ Q
  by_cases hμ : IsProbabilityMeasure μ ∧ IsDriftLaw μ Q
  · obtain ⟨hP, hD⟩ := hμ
    obtain ⟨η₀, C₀, C'', h0, ahom, X, hA, hH, hF, hS⟩ := h μ Q hD
    obtain ⟨C, hC⟩ := exists_homogenizesAboveWith (Q := Q) hA
    obtain ⟨C', hC'⟩ := exists_homogenizesWith (Q := Q) hH
    refine ⟨η₀, C₀, h0, ahom, X, C, C', C'', fun Ω _ P _ b hb hl => ?_⟩
    refine ⟨hC Ω P b hb hl, hC' Ω P b hb hl, fun η hη => ?_, fun U hU hne => ?_⟩
    · subst hl
      exact Process.flowsTo_of hK hR hb hη.1 (hF η hη).diffusivity (hF η hη).second
        (hF η hη).coupling (hF η hη).asymptotics (hF η hη).limit
    · obtain ⟨l, hl0, hev, hrate⟩ := hS U hU hne
      subst hl
      exact ⟨l, hl0, hev, fun η hη => MainTransfer.sharpRate_of
        (Drift.Law.proof_of Drift.Sigma.proof) Killed.Data.proof hb hU (hrate η hη)⟩
  · refine ⟨1, 0, one_pos, fun _ => 1, fun _ _ => 4, fun _ => 0, fun _ _ => 0, 0,
      fun Ω _ P _ b hb hl => (hμ ?_).elim⟩
    subst hl
    have h1 := Drift.Law.proof_of Drift.Sigma.proof Ω P b Q hb
    exact ⟨h1.2.1, h1.2.2.1⟩

end PlanarDrift
