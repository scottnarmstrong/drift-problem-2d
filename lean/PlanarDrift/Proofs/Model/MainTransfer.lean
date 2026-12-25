module

public import PlanarDrift.Defs.FlowSpace
public import PlanarDrift.Proofs.Model.SetupTransfer
public import PlanarDrift.Statements.Model.Theorems

/-! `MainTheorems.proof_of`, `TheoremA.proof_of` and `TheoremC.proof_of`: Theorems A and C for a
random drift on any probability space, from the space of drifts (§1.2, §1.4, the passage
§1.1, §1.8).

The random length on `Ω` is `ω ↦ X η [b ω]`. The unique solvability is that of `Killed.Data`, and
"almost surely" is transferred by the map `ω ↦ [b ω]`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal Gradient

namespace PlanarDrift

universe u

namespace MainTransfer

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {b : Ω → Plane → Plane} {Q : ℝ}

/-- The drift of the equation at the scale `R` does not change, up to null sets, if `b ω` is
replaced by the canonical representative of its class. -/
theorem field_ae_eq (hb : IsRandomDrift P b Q) (ω : Ω) (c : ℝ) {R : ℝ} (hR : R ≠ 0) :
    (fun x => c • b ω (R • x)) =ᵐ[volume] fun x => c • (Drift.ofField (b ω)) (R • x) :=
  (((Measure.quasiMeasurePreserving_smul volume hR).ae_eq_comp
    (ofField_ae_eq_of_drift hb ω)).fun_comp fun v => c • v).symm

/-- `h(x) = x₁` is in `H¹` of every bounded open set. -/
private theorem isH1_first {U : Set Plane} (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    IsH1 U (fun x => x 0) (∇ fun x : Plane => x 0) := by
  obtain ⟨C, hC⟩ := hUb.subset_ball 0
  have hsub : U ⊆ openSquare 0 (2 * C) := by
    intro x hx i
    have hxC : ‖x‖ < C := by simpa using hC hx
    have hi : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    simpa using hi.trans_lt hxC
  have hf : ContDiff ℝ 1 fun x : Plane => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  exact (LocalSpace.isH1_of_contDiff hf 0 (2 * C)).mono hU hsub

/-- The clauses of Theorem A with random lengths, from the space of drifts. -/
private theorem homogenizesAbove_of [IsProbabilityMeasure P] (hL : Drift.Law.Stmt.{u})
    (hD : Killed.Data.Stmt) {η₀ C₀ : ℝ} {ahom : ℝ → ℝ} {X : ℝ → Drift → ℝ≥0∞}
    (hb : IsRandomDrift P b Q) (h : HomogenizesAboveOn (driftLaw P b) η₀ C₀ ahom X) :
    HomogenizesAbove P b η₀ C₀ ahom fun η ω => X η (Drift.ofField (b ω)) := by
  obtain ⟨hm, -, -, hσ⟩ := hL Ω P b Q hb
  refine ⟨fun η hη => ?_, fun U hU => ?_⟩
  · obtain ⟨hahom, hXm, hX4, htail⟩ := h.1 η hη
    refine ⟨hahom, ?_, fun ω => hX4 _, fun R hR => ?_⟩
    · rw [hσ univ isOpen_univ, Drift.sigma_univ]
      exact hXm.comp (comap_measurable _)
    · have h1 := htail R hR
      rw [driftLaw, Measure.map_apply hm (measurableSet_lt measurable_const hXm)] at h1
      exact h1
  · obtain ⟨C, hC⟩ := h.2 U hU
    refine ⟨C, fun η hη ω R hR f Df h' Dh D2h hf hh => ?_⟩
    obtain ⟨hahom, -, hX4, -⟩ := h.1 η hη
    have h4 : (4 : ℝ≥0∞) ≤ ENNReal.ofReal R := (hX4 _).trans hR
    have hR4 : (4 : ℝ) ≤ R := ENNReal.ofNat_le_ofReal.1 h4
    have hR0 : R ≠ 0 := by linarith
    refine ⟨?_, ?_, fun uR ubar h1 h2 => ?_⟩
    · exact uniquelySolvable_of hD hU.isOpen hU.isBounded one_pos
        (b := fun x => b ω (R • x))
        ((hb.measurable.comp measurable_prodMk_left).comp (measurable_const_smul R))
        (fun x => hb.bound ω _) hf.memLp hh.isH1
    · have h0 : 0 < ahom η := lt_of_lt_of_le (by norm_num) hahom.1
      have := uniquelySolvable_of hD hU.isOpen hU.isBounded h0 (b := 0) (β := 0) measurable_zero
        (fun x => by simp) hf.memLp hh.isH1
      simp only [zero_smul] at this
      exact this
    · exact hC η hη _ R hR f Df h' Dh D2h hf hh uR ubar
        (solvesDirichlet_congr (field_ae_eq hb ω _ hR0) h1) h2

/-- The clauses of Theorem C for one `η` and one domain, from the space of drifts. -/
theorem sharpRate_of [IsProbabilityMeasure P] (hL : Drift.Law.Stmt.{u})
    (hD : Killed.Data.Stmt) (hb : IsRandomDrift P b Q) {η l : ℝ} {U : Set Plane}
    (hU : IsLipschitzDomain U) (h : SharpRateOn (driftLaw P b) η U l) :
    (∀ ω, ∀ R : ℝ, 0 < R →
        UniquelySolvable U 1 (fun x => (η * R) • b ω (R • x)) 0 (fun x => x 0)) ∧
      ∀ᵐ ω ∂P, ∀ u : ℝ → Plane → ℝ,
        (∀ R : ℝ, 0 < R →
          SolvesDirichlet U 1 (fun x => (η * R) • b ω (R • x)) 0 (fun x => x 0) (u R)) →
        limsup (fun R : ℝ => ENNReal.ofReal √(Real.log R / Real.log (Real.log R)) *
          eLpNorm (fun x => u R x - x 0) 2 (volume.restrict U)) atTop =
          ENNReal.ofReal (√(8 * Real.pi) / l) := by
  obtain ⟨hm, -, -, -⟩ := hL Ω P b Q hb
  refine ⟨fun ω R _ => ?_, ?_⟩
  · exact uniquelySolvable_of hD hU.isOpen hU.isBounded one_pos
      (b := fun x => b ω (R • x))
      ((hb.measurable.comp measurable_prodMk_left).comp (measurable_const_smul R))
      (fun x => hb.bound ω _) MemLp.zero (isH1_first hU.isOpen hU.isBounded)
  · filter_upwards [ae_of_ae_map hm.aemeasurable h] with ω hω u hu
    exact hω u fun R hR => solvesDirichlet_congr (field_ae_eq hb ω _ hR.ne') (hu R hR)

end MainTransfer

open MainTransfer

/-- **All main theorems** for a random drift, from those on the space of drifts. -/
theorem MainTheorems.proof_of (hM : Drift.MainTheorems.Stmt) (hL : Drift.Law.Stmt.{u})
    (hD : Killed.Data.Stmt) (hK : Process.ParticleKernel.Stmt.{u})
    (hR : Process.Running.Stmt.{u}) : MainTheorems.Stmt.{u} := by
  intro Ω _ P _ b Q hb
  have hP := (hL Ω P b Q hb).2.1
  obtain ⟨η₀, C₀, C, h0, ahom, X, hA, hH, hF, hS⟩ := hM (driftLaw P b) Q (hL Ω P b Q hb).2.2.1
  refine ⟨η₀, C₀, C, h0, ahom, fun η ω => X η (Drift.ofField (b ω)),
    homogenizesAbove_of hL hD hb hA, homogenizesTo_of hL hD hb hH, fun η hη => ?_,
    fun U hU hne => ?_⟩
  · exact Process.flowsTo_of hK hR hb hη.1 (hF η hη).diffusivity (hF η hη).second
      (hF η hη).coupling (hF η hη).asymptotics (hF η hη).limit
  · obtain ⟨l, hl, hev, hrate⟩ := hS U hU hne
    exact ⟨l, hl, hev, fun η hη => sharpRate_of hL hD hb hU (hrate η hη)⟩

/-- **Theorem A** with random lengths, from `Drift.Common` on the space of drifts. -/
theorem TheoremA.proof_of (hC : Drift.Common.Stmt) (hL : Drift.Law.Stmt.{u})
    (hD : Killed.Data.Stmt) : TheoremA.Stmt.{u} := by
  intro Ω _ P _ b Q hb
  have hP := (hL Ω P b Q hb).2.1
  obtain ⟨Cst, P₀, -, h⟩ := hC (driftLaw P b) Q (hL Ω P b Q hb).2.2.1
  obtain ⟨η₀, C₀, -, h0, ahom, X, hA, -, -⟩ := h P₀ le_rfl
  exact ⟨η₀, C₀, h0, ahom, fun η ω => X η (Drift.ofField (b ω)),
    MainTransfer.homogenizesAbove_of hL hD hb hA⟩

/-- **Theorem C**, from all main theorems together. -/
theorem TheoremC.proof_of (hM : MainTheorems.Stmt.{u}) : TheoremC.Stmt.{u} := by
  intro Ω _ P _ b Q hb
  obtain ⟨η₀, C₀, -, h0, ahom, X, hA, -, -, hS⟩ := hM Ω P b Q hb
  exact ⟨η₀, C₀, h0, ahom, X, hA, hS⟩

/-- Theorem A with random lengths is part of the main theorems together. -/
theorem TheoremA.of_mainTheorems (hM : MainTheorems.Stmt.{u}) : TheoremA.Stmt.{u} := by
  intro Ω _ P _ b Q hb
  obtain ⟨η₀, C₀, -, h0, ahom, X, hA, -⟩ := hM Ω P b Q hb
  exact ⟨η₀, C₀, h0, ahom, X, hA⟩

/-- The estimate (1.3), `SingleScale`, is part of the main theorems together. -/
theorem SingleScale.of_mainTheorems (hM : MainTheorems.Stmt.{u}) : SingleScale.Stmt.{u} := by
  intro Ω _ P _ b Q hb
  obtain ⟨η₀, -, -, h0, ahom, -, -, hH, -⟩ := hM Ω P b Q hb
  exact ⟨η₀, h0, ahom, hH⟩

/-- Theorem B is part of the main theorems together. -/
theorem TheoremB.of_mainTheorems (hM : MainTheorems.Stmt.{u}) : TheoremB.Stmt.{u} := by
  intro Ω _ P _ b Q hb
  obtain ⟨η₀, -, C, h0, ahom, -, -, hH, hF, -⟩ := hM Ω P b Q hb
  exact ⟨η₀, h0, ahom, hH, C, hF⟩

end PlanarDrift
