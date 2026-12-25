module

public import Comparator.Main.SolutionBasic
import PlanarDrift.Proofs.Closing.Corollaries
import PlanarDrift.Proofs.Closing.Model1
import PlanarDrift.Proofs.Closing.Sharp2
import PlanarDrift.Proofs.Closing.Theorems

/-!
# Proof of the challenge

The copied definitions unfold to those of the library. The structures among them are matched field
by field; then each copied statement is the library's statement, and the library proves it.
-/

namespace PlanarDriftComparator.Main

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

universe u

private theorem isRandomDrift_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Ω → Plane → Plane) (Q : ℝ) : IsRandomDrift P b Q ↔ PlanarDrift.IsRandomDrift P b Q :=
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩,
    fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

private theorem isLipschitzDomain_iff (U : Set Plane) :
    IsLipschitzDomain U ↔ PlanarDrift.IsLipschitzDomain U :=
  ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

private theorem isTest_iff (U : Set Plane) (φ : Plane → ℝ) :
    IsTest U φ ↔ PlanarDrift.IsTest U φ :=
  ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

private theorem isH1_iff (U : Set Plane) (v : Plane → ℝ) (p : Plane → Plane) :
    IsH1 U v p ↔ PlanarDrift.IsH1 U v p :=
  ⟨fun ⟨a, b, c⟩ => ⟨a, b, fun φ h => c φ ((isTest_iff U φ).2 h)⟩,
    fun ⟨a, b, c⟩ => ⟨a, b, fun φ h => c φ ((isTest_iff U φ).1 h)⟩⟩

private theorem isH10_iff (U : Set Plane) (v : Plane → ℝ) (p : Plane → Plane) :
    IsH10 U v p ↔ PlanarDrift.IsH10 U v p := by
  constructor
  · rintro ⟨h, φ, h1, h2⟩
    exact ⟨(isH1_iff U v p).1 h, φ, fun n => (isTest_iff U _).1 (h1 n), h2⟩
  · rintro ⟨h, φ, h1, h2⟩
    exact ⟨(isH1_iff U v p).2 h, φ, fun n => (isTest_iff U _).2 (h1 n), h2⟩

private theorem isH2_iff (U : Set Plane) (h : Plane → ℝ) (p : Plane → Plane)
    (H : Fin 2 → Plane → Plane) : IsH2 U h p H ↔ PlanarDrift.IsH2 U h p H :=
  ⟨fun ⟨a, b⟩ => ⟨(isH1_iff U h p).1 a, fun i => (isH1_iff U _ _).1 (b i)⟩,
    fun ⟨a, b⟩ => ⟨(isH1_iff U h p).2 a, fun i => (isH1_iff U _ _).2 (b i)⟩⟩

private theorem solvesDirichlet_iff (U : Set Plane) (σ : ℝ) (β : Plane → Plane)
    (f h v : Plane → ℝ) : SolvesDirichlet U σ β f h v ↔ PlanarDrift.SolvesDirichlet U σ β f h v := by
  unfold SolvesDirichlet PlanarDrift.SolvesDirichlet
  simp only [isH1_iff, isH10_iff, isTest_iff]

private theorem uniquelySolvable_iff (U : Set Plane) (σ : ℝ) (β : Plane → Plane)
    (f h : Plane → ℝ) : UniquelySolvable U σ β f h ↔ PlanarDrift.UniquelySolvable U σ β f h := by
  unfold UniquelySolvable PlanarDrift.UniquelySolvable
  simp only [solvesDirichlet_iff]

private theorem isParticle_iff (η : ℝ) (β : Plane → Plane) (x : Plane) (Px : Measure Path) :
    IsParticle η β x Px ↔ PlanarDrift.IsParticle η β x Px :=
  ⟨fun ⟨a, b, c⟩ => ⟨a, b, fun φ h => c φ ((isTest_iff _ φ).2 h)⟩,
    fun ⟨a, b, c⟩ => ⟨a, b, fun φ h => c φ ((isTest_iff _ φ).1 h)⟩⟩

private theorem homogenizesTo_iff {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Ω → Plane → Plane) (η₀ : ℝ) (ahom : ℝ → ℝ) :
    HomogenizesTo P b η₀ ahom ↔ PlanarDrift.HomogenizesTo P b η₀ ahom := by
  unfold HomogenizesTo PlanarDrift.HomogenizesTo
  simp only [isLipschitzDomain_iff, isH1_iff, isH2_iff, uniquelySolvable_iff, solvesDirichlet_iff]
  exact Iff.rfl

private theorem flowsTo_iff {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Ω → Plane → Plane) (Q η C ahom : ℝ) :
    FlowsTo P b Q η C ahom ↔ PlanarDrift.FlowsTo P b Q η C ahom := by
  unfold FlowsTo PlanarDrift.FlowsTo
  simp only [isParticle_iff]
  exact Iff.rfl

private theorem theoremB (H : PlanarDrift.TheoremB.Stmt.{u}) : TheoremB.{u} := by
  intro Ω _ P _ b Q hb
  obtain ⟨η₀, h0, ahom, h1, C, h2⟩ := H Ω P b Q ((isRandomDrift_iff P b Q).1 hb)
  exact ⟨η₀, h0, ahom, (homogenizesTo_iff P b η₀ ahom).2 h1, C,
    fun η hη => (flowsTo_iff P b Q η C _).2 (h2 η hη)⟩

private theorem singleScale (H : PlanarDrift.SingleScale.Stmt.{u}) : SingleScale.{u} := by
  intro Ω _ P _ b Q hb
  obtain ⟨η₀, h0, ahom, h1⟩ := H Ω P b Q ((isRandomDrift_iff P b Q).1 hb)
  exact ⟨η₀, h0, ahom, (homogenizesTo_iff P b η₀ ahom).2 h1⟩

private theorem homogenizesAbove_iff {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Ω → Plane → Plane) (η₀ C₀ : ℝ) (ahom : ℝ → ℝ) (X : ℝ → Ω → ℝ≥0∞) :
    HomogenizesAbove P b η₀ C₀ ahom X ↔ PlanarDrift.HomogenizesAbove P b η₀ C₀ ahom X := by
  unfold HomogenizesAbove PlanarDrift.HomogenizesAbove
  simp only [isLipschitzDomain_iff, isH1_iff, isH2_iff, uniquelySolvable_iff, solvesDirichlet_iff]
  exact Iff.rfl

private theorem isDirichletEigenvalue_iff (U : Set Plane) (l : ℝ) :
    IsDirichletEigenvalue U l ↔ PlanarDrift.IsDirichletEigenvalue U l := by
  unfold IsDirichletEigenvalue PlanarDrift.IsDirichletEigenvalue
  simp only [isH10_iff, isTest_iff]

private theorem isFirstEigenvalue_iff (U : Set Plane) (l : ℝ) :
    IsFirstEigenvalue U l ↔ PlanarDrift.IsFirstEigenvalue U l := by
  unfold IsFirstEigenvalue PlanarDrift.IsFirstEigenvalue
  simp only [isDirichletEigenvalue_iff]

private theorem sharpRate_iff {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Ω → Plane → Plane) (η₀ : ℝ) : SharpRate P b η₀ ↔ PlanarDrift.SharpRate P b η₀ := by
  unfold SharpRate PlanarDrift.SharpRate
  simp only [isLipschitzDomain_iff, isFirstEigenvalue_iff, uniquelySolvable_iff,
    solvesDirichlet_iff]

private theorem theoremA (H : PlanarDrift.TheoremA.Stmt.{u}) : TheoremA.{u} := by
  intro Ω _ P _ b Q hb
  obtain ⟨η₀, C₀, h0, ahom, X, h1⟩ := H Ω P b Q ((isRandomDrift_iff P b Q).1 hb)
  exact ⟨η₀, C₀, h0, ahom, X, (homogenizesAbove_iff P b η₀ C₀ ahom X).2 h1⟩

private theorem theoremC (H : PlanarDrift.TheoremC.Stmt.{u}) : TheoremC.{u} := by
  intro Ω _ P _ b Q hb
  obtain ⟨η₀, C₀, h0, ahom, X, h1, h2⟩ := H Ω P b Q ((isRandomDrift_iff P b Q).1 hb)
  exact ⟨η₀, C₀, h0, ahom, X, (homogenizesAbove_iff P b η₀ C₀ ahom X).2 h1,
    (sharpRate_iff P b η₀).2 h2⟩

private theorem mainTheorems (H : PlanarDrift.MainTheorems.Stmt.{u}) : MainTheorems.{u} := by
  intro Ω _ P _ b Q hb
  obtain ⟨η₀, C₀, C, h0, ahom, X, h1, h2, h3, h4⟩ := H Ω P b Q ((isRandomDrift_iff P b Q).1 hb)
  exact ⟨η₀, C₀, C, h0, ahom, X, (homogenizesAbove_iff P b η₀ C₀ ahom X).2 h1,
    (homogenizesTo_iff P b η₀ ahom).2 h2, fun η hη => (flowsTo_iff P b Q η C _).2 (h3 η hη),
    (sharpRate_iff P b η₀).2 h4⟩

private theorem homogenizesWith_iff {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Ω → Plane → Plane) (η₀ : ℝ) (ahom : ℝ → ℝ) (C : Set Plane → ℝ → ℝ) :
    HomogenizesWith P b η₀ ahom C ↔ PlanarDrift.HomogenizesWith P b η₀ ahom C := by
  unfold HomogenizesWith PlanarDrift.HomogenizesWith
  simp only [isLipschitzDomain_iff, isH1_iff, isH2_iff, uniquelySolvable_iff, solvesDirichlet_iff]
  exact Iff.rfl

private theorem homogenizesAboveWith_iff {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Ω → Plane → Plane) (η₀ C₀ : ℝ) (ahom : ℝ → ℝ) (X : ℝ → Ω → ℝ≥0∞) (C : Set Plane → ℝ) :
    HomogenizesAboveWith P b η₀ C₀ ahom X C ↔
      PlanarDrift.HomogenizesAboveWith P b η₀ C₀ ahom X C := by
  unfold HomogenizesAboveWith PlanarDrift.HomogenizesAboveWith
  simp only [isLipschitzDomain_iff, isH1_iff, isH2_iff, uniquelySolvable_iff, solvesDirichlet_iff]
  exact Iff.rfl

/-! The two spaces of drifts are the same, with the same distance and the same Borel sets. -/

private instance : BorelSpace Drift := ⟨rfl⟩

private noncomputable def toLibrary (d : Drift) : PlanarDrift.Drift := ⟨d.toLp, d.ae_norm_le⟩

private noncomputable def ofLibrary (d : PlanarDrift.Drift) : Drift := ⟨d.toLp, d.ae_norm_le⟩

private noncomputable def driftEquiv : Drift ≃ᵐ PlanarDrift.Drift where
  toFun := toLibrary
  invFun := ofLibrary
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (show Isometry toLibrary from fun _ _ => rfl).continuous.measurable
  measurable_invFun := (show Isometry ofLibrary from fun _ _ => rfl).continuous.measurable

private theorem driftEquiv_ofField (f : Plane → Plane) :
    driftEquiv (Drift.ofField f) = PlanarDrift.Drift.ofField f := by
  unfold Drift.ofField PlanarDrift.Drift.ofField
  split_ifs <;> rfl

private theorem driftLaw_eq {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (b : Ω → Plane → Plane) (Q : ℝ) (hb : PlanarDrift.IsRandomDrift P b Q) :
    PlanarDrift.driftLaw P b = (driftLaw P b).map driftEquiv := by
  have h := driftEquiv.symm.measurable.comp (PlanarDrift.Drift.Law.proof Ω P b Q hb).1
  unfold driftLaw PlanarDrift.driftLaw
  simp only [Function.comp_def, ← driftEquiv_ofField, MeasurableEquiv.symm_apply_apply] at h ⊢
  exact (Measure.map_map driftEquiv.measurable h).symm

private theorem mainConstantsOfLaw (H : PlanarDrift.MainConstantsOfLaw.{u}) :
    MainConstantsOfLaw.{u} := by
  intro μ Q
  obtain ⟨η₀, C₀, h0, ahom, X, C, C', C'', h⟩ := H (μ.map driftEquiv) Q
  refine ⟨η₀, C₀, h0, ahom, fun η d => X η (driftEquiv d), C, C', C'', fun Ω _ P _ b hb hl => ?_⟩
  have hb := (isRandomDrift_iff P b Q).1 hb
  obtain ⟨h1, h2, h3, h4⟩ := h Ω P b hb (by rw [driftLaw_eq P b Q hb, hl])
  simp only [driftEquiv_ofField]
  exact ⟨(homogenizesAboveWith_iff P b η₀ C₀ ahom _ C).2 h1,
    (homogenizesWith_iff P b η₀ ahom C').2 h2, fun η hη => (flowsTo_iff P b Q η C'' _).2 (h3 η hη),
    (sharpRate_iff P b η₀).2 h4⟩

/-- Theorem A, the estimate (1.3), Theorems B and C, all of them together, and with constants which
depend only on the law of the drift. -/
public theorem main :
    TheoremA ∧ SingleScale ∧ TheoremB ∧ TheoremC ∧ MainTheorems ∧ MainConstantsOfLaw :=
  ⟨theoremA PlanarDrift.TheoremA.proof, singleScale PlanarDrift.SingleScale.proof,
    theoremB PlanarDrift.TheoremB.proof, theoremC PlanarDrift.TheoremC.proof,
    mainTheorems PlanarDrift.MainTheorems.proof, mainConstantsOfLaw PlanarDrift.mainConstantsOfLaw⟩

end PlanarDriftComparator.Main
