module

public import PlanarDrift.Proofs.Corollary.AlmostEverywhere
public import PlanarDrift.Proofs.Model.SetupTransfer
public import PlanarDrift.Statements.MainTheorems

/-! All main theorems for fields which are bounded only almost everywhere (a corollary of
Theorems A, B, C and of the estimate (1.3), §1.1, §1.2, §1.4).

`MainTheorems` asks `|b| ≤ 1` at every point. If the bound holds almost everywhere for
every realization, then Theorem A, the estimate (1.3) and Theorem C hold for `b` itself, and
Theorem B for the representative `cutOne b`, with one `η₀` and one `ahom`. The reason is that the
equations and the information of the field do not see null sets, while the equation of the particle
uses the values at points. The main theorems enter as a hypothesis. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal

namespace PlanarDrift

universe u

/-! ### The field and its representative -/

private theorem restrictField_cutOne {Ω : Type*} {b : Ω → Plane → Plane} {ω : Ω}
    (h : ∀ᵐ x, ‖b ω x‖ ≤ 1) (U : Set Plane) :
    restrictField U (cutOne b ω) = restrictField U (b ω) :=
  funext fun _ => integral_congr_ae (ae_restrict_of_ae (h.mono fun _ hx => ite_eq_left hx))

private theorem fieldSigma_cutOne {Ω : Type*} {b : Ω → Plane → Plane}
    (h : ∀ ω, ∀ᵐ x, ‖b ω x‖ ≤ 1) (U : Set Plane) : fieldSigma (cutOne b) U = fieldSigma b U := by
  unfold fieldSigma
  simp only [restrictField_cutOne (h _)]

/-- The Dirichlet problem at the scale `R ≠ 0` does not see the change of representative. -/
private theorem solvesDirichlet_cutOne {Ω : Type*} {b : Ω → Plane → Plane} {ω : Ω}
    (h : ∀ᵐ x, ‖b ω x‖ ≤ 1) (U : Set Plane) (σ c : ℝ) {R : ℝ} (hR : R ≠ 0)
    (f g u : Plane → ℝ) :
    SolvesDirichlet U σ (fun x => c • cutOne b ω (R • x)) f g u =
      SolvesDirichlet U σ (fun x => c • b ω (R • x)) f g u := by
  have h1 : cutOne b ω =ᵐ[volume] b ω := h.mono fun _ hx => ite_eq_left hx
  have h2 : (fun x => c • cutOne b ω (R • x)) =ᵐ[volume] fun x => c • b ω (R • x) :=
    ((Measure.quasiMeasurePreserving_smul volume hR).ae_eq_comp h1).fun_comp fun v => c • v
  exact propext ⟨solvesDirichlet_congr h2, solvesDirichlet_congr h2.symm⟩

/-! ### The clauses of the main theorems -/

private theorem homogenizesAbove_of_cutOne {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Ω → Plane → Plane} (hbound : ∀ ω, ∀ᵐ x, ‖b ω x‖ ≤ 1) {η₀ C₀ : ℝ} {ahom : ℝ → ℝ}
    {X : ℝ → Ω → ℝ≥0∞} (H : HomogenizesAbove P (cutOne b) η₀ C₀ ahom X) :
    HomogenizesAbove P b η₀ C₀ ahom X := by
  refine ⟨fun η hη => fieldSigma_cutOne hbound univ ▸ H.1 η hη, fun U hU => ?_⟩
  obtain ⟨C, hC⟩ := H.2 U hU
  refine ⟨C, fun η hη ω R hR f Df h Dh D2h hf hh => ?_⟩
  have h4 : (4 : ℝ≥0∞) ≤ ENNReal.ofReal R := ((H.1 η hη).2.2.1 ω).trans hR
  have hR4 : (4 : ℝ) ≤ R := ENNReal.ofNat_le_ofReal.1 h4
  have hR0 : R ≠ 0 := by linarith
  have key := hC η hη ω R hR f Df h Dh D2h hf hh
  simpa only [UniquelySolvable, solvesDirichlet_cutOne (hbound ω) _ _ _ hR0] using key

private theorem homogenizesTo_of_cutOne {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Ω → Plane → Plane} (hbound : ∀ ω, ∀ᵐ x, ‖b ω x‖ ≤ 1) {η₀ : ℝ} {ahom : ℝ → ℝ}
    (H : HomogenizesTo P (cutOne b) η₀ ahom) : HomogenizesTo P b η₀ ahom := by
  refine ⟨H.1, fun U hU ε hε => ?_⟩
  obtain ⟨C, hC⟩ := H.2 U hU ε hε
  refine ⟨C, fun η hη R hR => ?_⟩
  have hR0 : R ≠ 0 := by positivity
  have hsol (ω : Ω) (f h u : Plane → ℝ) :=
    solvesDirichlet_cutOne (hbound ω) U 1 (η * R) hR0 f h u
  obtain ⟨huni, G, hG, hPG, hest⟩ := hC η hη R hR
  refine ⟨?_, G, fieldSigma_cutOne hbound univ ▸ hG, hPG, ?_⟩
  · simpa only [UniquelySolvable, hsol] using huni
  · simpa only [hsol] using hest

private theorem sharpRate_of_cutOne {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Ω → Plane → Plane} (hbound : ∀ ω, ∀ᵐ x, ‖b ω x‖ ≤ 1) {η₀ : ℝ}
    (H : SharpRate P (cutOne b) η₀) : SharpRate P b η₀ := by
  intro U hU hne
  obtain ⟨l, hl, hev, hrate⟩ := H U hU hne
  refine ⟨l, hl, hev, fun η hη => ?_⟩
  obtain ⟨huni, hae⟩ := hrate η hη
  refine ⟨fun ω R hR => ?_, ?_⟩
  · simpa only [UniquelySolvable, solvesDirichlet_cutOne (hbound ω) _ _ _ hR.ne'] using
      huni ω R hR
  · filter_upwards [hae] with ω hω u hu
    refine hω u fun R hR => ?_
    rw [solvesDirichlet_cutOne (hbound ω) _ _ _ hR.ne']
    exact hu R hR

/-- **All main theorems** if `|b ω| ≤ 1` almost everywhere for every realization, with one `η₀` and
one `ahom` (§1.1, §1.2, §1.4): Theorem A, the estimate (1.3) and Theorem C for
`b` itself, and Theorem B for its representative `cutOne b`. -/
theorem mainTheorems_ae_of (H : MainTheorems.Stmt.{u}) : ∀ (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Ω → Plane → Plane) (Q : ℝ),
    IsRandomDriftAE P b Q → (∀ ω, ∀ᵐ x, ‖b ω x‖ ≤ 1) →
    ∃ η₀ C₀ C : ℝ, 0 < η₀ ∧ ∃ (ahom : ℝ → ℝ) (X : ℝ → Ω → ℝ≥0∞),
      HomogenizesAbove P b η₀ C₀ ahom X ∧ HomogenizesTo P b η₀ ahom ∧
      (∀ η ∈ Ioc 0 η₀, FlowsTo P (cutOne b) Q η C (ahom η)) ∧ SharpRate P b η₀ := by
  intro Ω _ P _ b Q hb hbound
  obtain ⟨η₀, C₀, C, h0, ahom, X, hA, hH, hF, hS⟩ := H Ω P (cutOne b) Q hb.cutOne.1
  exact ⟨η₀, C₀, C, h0, ahom, X, homogenizesAbove_of_cutOne hbound hA,
    homogenizesTo_of_cutOne hbound hH, hF, sharpRate_of_cutOne hbound hS⟩

end PlanarDrift
