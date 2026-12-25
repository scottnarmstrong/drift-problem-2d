module

public import PlanarDrift.Statements.Main
public import PlanarDrift.Proofs.Model.Covariance.CovInt

/-! Fields which are bounded only almost everywhere (a corollary of Theorems A and B,
§1.1, §1.2, §1.4).

The main theorems ask `|b| ≤ 1` at every point. If the bound holds only almost everywhere,
the representative `cutOne b` satisfies all assumptions, and it agrees with `b` almost everywhere.
If the bound holds almost everywhere for every realization, then (1.3) holds for `b` itself,
and Theorem B for its representative. Theorem B enters as a hypothesis. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift

/-- The assumptions on the drift with the bound `|b| ≤ 1` almost everywhere only. -/
structure IsRandomDriftAE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (b : Ω → Plane → Plane)
    (Q : ℝ) : Prop where
  /-- `b` is a random vector field. -/
  measurable : Measurable (Function.uncurry b)
  /-- `|b| ≤ 1` almost everywhere. -/
  bound : ∀ᵐ ω ∂P, ∀ᵐ x, ‖b ω x‖ ≤ 1
  /-- (P1) Stationarity: `b(· + z)` has the law of `b` for every `z ∈ ℤ²`. -/
  stationary : ∀ z : Fin 2 → ℤ, SameLaw P (fun ω x => b ω (x + latticePoint z)) b
  /-- (P2) Finite range: the restrictions of `b` to two (open) sets at distance at least one are
  independent. The paper says it for any two sets, so this assumes less. -/
  independent : ∀ U V : Set Plane, IsOpen U → IsOpen V → (∀ x ∈ U, ∀ y ∈ V, 1 ≤ dist x y) →
    Indep (fieldSigma b U) (fieldSigma b V) P
  /-- (P3) Isotropy: `Oᵗ b(O ·)` has the law of `b` for every symmetry `O` of `(-1,1)²`. -/
  isotropic : ∀ O : Plane ≃ₗᵢ[ℝ] Plane, O '' openSquare 0 2 = openSquare 0 2 →
    SameLaw P (fun ω x => O.symm (b ω (O x))) b
  /-- (P4) The left side of (1.1) is `Q I`. -/
  covariance : ∀ i j, covIntegral P b i j = if i = j then Q else 0
  /-- (P4) Nondegeneracy. -/
  nondegenerate : 0 < Q

/-- The representative of the field whose values are at most one at every point. -/
noncomputable def cutOne {Ω : Type*} (b : Ω → Plane → Plane) (ω : Ω) (x : Plane) : Plane :=
  open Classical in if ‖b ω x‖ ≤ 1 then b ω x else 0

end PlanarDrift

end

public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace PlanarDrift

universe u

/-! ### Fields which agree almost everywhere -/

private theorem restrictField_congr_ae (U : Set Plane) {β γ : Plane → Plane}
    (h : β =ᵐ[volume] γ) : restrictField U β = restrictField U γ :=
  funext fun _ => integral_congr_ae (ae_restrict_of_ae h)

private theorem sameLaw_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b b' c c' : Ω → Plane → Plane} (hb : ∀ᵐ ω ∂P, b' ω =ᵐ[volume] b ω)
    (hc : ∀ᵐ ω ∂P, c' ω =ᵐ[volume] c ω) (h : SameLaw P b c) : SameLaw P b' c' := by
  have key {d d' : Ω → Plane → Plane} (hd : ∀ᵐ ω ∂P, d' ω =ᵐ[volume] d ω) :
      P.map (fun ω => restrictField univ (d' ω)) = P.map (fun ω => restrictField univ (d ω)) :=
    Measure.map_congr (hd.mono fun _ hω => restrictField_congr_ae univ hω)
  unfold SameLaw at h ⊢
  rw [key hb, key hc, h]

private theorem measurable_uncurry_cutOne {Ω : Type*} [MeasurableSpace Ω]
    {b : Ω → Plane → Plane} (hb : Measurable (Function.uncurry b)) :
    Measurable (Function.uncurry (cutOne b)) :=
  Measurable.ite (measurableSet_le hb.norm measurable_const) hb measurable_const

private theorem norm_cutOne_le {Ω : Type*} (b : Ω → Plane → Plane) (ω : Ω) (x : Plane) :
    ‖cutOne b ω x‖ ≤ 1 := by
  unfold cutOne
  split_ifs with h
  · exact h
  · simp

private theorem cutOne_ae_eq {Ω : Type*} {b : Ω → Plane → Plane} {ω : Ω}
    (h : ∀ᵐ x, ‖b ω x‖ ≤ 1) : cutOne b ω =ᵐ[volume] b ω :=
  h.mono fun _ hx => ite_eq_left hx

/-- The assumptions with the bound almost everywhere give the assumptions for `cutOne b`. -/
theorem IsRandomDriftAE.cutOne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Ω → Plane → Plane} {Q : ℝ} (h : IsRandomDriftAE P b Q) [IsProbabilityMeasure P] :
    IsRandomDrift P (cutOne b) Q ∧ ∀ᵐ ω ∂P, cutOne b ω =ᵐ[volume] b ω := by
  have hae : ∀ᵐ ω ∂P, PlanarDrift.cutOne b ω =ᵐ[volume] b ω :=
    h.bound.mono fun _ hω => cutOne_ae_eq hω
  refine ⟨?_, hae⟩
  constructor
  case measurable => exact measurable_uncurry_cutOne h.measurable
  case bound => exact norm_cutOne_le b
  case stationary =>
    intro z
    refine sameLaw_congr_ae ?_ hae (h.stationary z)
    exact hae.mono fun _ hω =>
      (measurePreserving_add_right volume (latticePoint z)).quasiMeasurePreserving.ae_eq_comp hω
  case independent =>
    intro U V hU hV hd
    have key (W : Set Plane) : (fun ω => restrictField W (b ω)) =ᵐ[P]
        fun ω => restrictField W (PlanarDrift.cutOne b ω) :=
      hae.mono fun _ hω => (restrictField_congr_ae W hω).symm
    have hi : IndepFun (fun ω => restrictField U (b ω)) (fun ω => restrictField V (b ω)) P :=
      h.independent U V hU hV hd
    exact hi.congr (key U) (key V)
  case isotropic =>
    intro O hO
    refine sameLaw_congr_ae ?_ hae (h.isotropic O hO)
    exact hae.mono fun _ hω =>
      (O.measurePreserving.quasiMeasurePreserving.ae_eq_comp hω).fun_comp O.symm
  case covariance =>
    intro i j
    rw [← h.covariance i j]
    have hset : MeasurableSet {q : Ω × Plane | ‖b q.1 q.2‖ ≤ 1} :=
      measurableSet_le h.measurable.norm measurable_const
    have hy : ∀ᵐ y : Plane, ∀ᵐ ω ∂P, PlanarDrift.cutOne b ω y = b ω y := by
      have h1 : ∀ᵐ y : Plane, ∀ᵐ ω ∂P, ‖b ω y‖ ≤ 1 :=
        (Measure.ae_ae_comm (p := fun ω y => ‖b ω y‖ ≤ 1) hset).1 h.bound
      exact h1.mono fun _ hy => hy.mono fun _ hω => ite_eq_left hω
    refine integral_congr_ae (.of_forall fun z => integral_congr_ae (ae_restrict_of_ae ?_))
    have hyz : ∀ᵐ y : Plane, ∀ᵐ ω ∂P, PlanarDrift.cutOne b ω (y + z) = b ω (y + z) :=
      (measurePreserving_add_right volume z).quasiMeasurePreserving.ae hy
    filter_upwards [hy, hyz] with y h1 h2
    exact CovFields.covariance_congr_ae (h1.mono fun _ hω => congrArg (fun v : Plane => v i) hω)
      (h2.mono fun _ hω => congrArg (fun v : Plane => v j) hω)
  case nondegenerate => exact h.nondegenerate

/-! ### Theorems A and B -/

private theorem solvesDirichlet_congr_ae {U : Set Plane} {σ : ℝ} {β γ : Plane → Plane}
    {f h u : Plane → ℝ} (hβ : β =ᵐ[volume] γ) :
    SolvesDirichlet U σ β f h u ↔ SolvesDirichlet U σ γ f h u := by
  refine exists_congr fun p => exists_congr fun q => and_congr_right' (and_congr_right'
    (forall₂_congr fun φ _ => ?_))
  have : ∫ x in U, ⟪β x, p x⟫ * φ x = ∫ x in U, ⟪γ x, p x⟫ * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hβ] with x hx
    rw [hx]
  rw [this]

/-- The estimate (1.3) sees the field only up to null sets, for every realization. -/
private theorem homogenizesTo_congr_ae {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {b b' : Ω → Plane → Plane} {η₀ : ℝ} {ahom : ℝ → ℝ} (hbb : ∀ ω, b' ω =ᵐ[volume] b ω)
    (H : HomogenizesTo P b' η₀ ahom) : HomogenizesTo P b η₀ ahom := by
  have hsig : fieldSigma b' univ = fieldSigma b univ := by
    unfold fieldSigma
    simp only [restrictField_congr_ae univ (hbb _)]
  refine ⟨H.1, fun U hU ε hε => ?_⟩
  obtain ⟨C, hC⟩ := H.2 U hU ε hε
  refine ⟨C, fun η hη R hR => ?_⟩
  have hR0 : R ≠ 0 := by positivity
  have hsol (ω : Ω) (f h u : Plane → ℝ) :
      SolvesDirichlet U 1 (fun x => (η * R) • b' ω (R • x)) f h u =
        SolvesDirichlet U 1 (fun x => (η * R) • b ω (R • x)) f h u :=
    propext <| solvesDirichlet_congr_ae <|
      ((Measure.quasiMeasurePreserving_smul volume hR0).ae_eq_comp (hbb ω)).fun_comp
        fun v => (η * R) • v
  obtain ⟨huni, G, hG, hPG, hest⟩ := hC η hη R hR
  refine ⟨?_, G, hsig ▸ hG, hPG, ?_⟩
  · simpa only [UniquelySolvable, hsol] using huni
  · simpa only [hsol] using hest

/-- The estimate (1.3) for `b` itself, and Theorem B for its representative, if `|b ω| ≤ 1` almost
everywhere for every realization. -/
theorem theoremB_ae_of (H : TheoremB.Stmt.{u}) : ∀ (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Ω → Plane → Plane) (Q : ℝ),
    IsRandomDriftAE P b Q → (∀ ω, ∀ᵐ x, ‖b ω x‖ ≤ 1) →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ ahom : ℝ → ℝ, HomogenizesTo P b η₀ ahom ∧
      ∃ C : ℝ, ∀ η ∈ Ioc 0 η₀, FlowsTo P (cutOne b) Q η C (ahom η) := by
  intro Ω _ P _ b Q hb hbound
  obtain ⟨η₀, hη₀, ahom, hhom, hflow⟩ := H Ω P (cutOne b) Q hb.cutOne.1
  exact ⟨η₀, hη₀, ahom, homogenizesTo_congr_ae (fun ω => cutOne_ae_eq (hbound ω)) hhom, hflow⟩

end PlanarDrift
