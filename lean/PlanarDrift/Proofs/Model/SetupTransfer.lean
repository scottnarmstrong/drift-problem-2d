module

public import PlanarDrift.Proofs.Bg.Spaces.Local
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Process.Assembly
public import PlanarDrift.Statements.Model.Drift
public import PlanarDrift.Statements.Model.Killed
public import PlanarDrift.Statements.Model.Transfer

/-! The reduction of Theorems A and B to the space of drifts (`u.model.transfer`, `t.A`, `t.B`;
§1.1, §1.2, §1.4, §1.8). -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

universe u

/-! ### Unique solvability -/

private theorem integral_eq {U : Set Plane} {b p : Plane → Plane} {u φ : Plane → ℝ} (β : ℝ)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hp : MemLp p 2 (volume.restrict U))
    (hφ : IsTest U φ) :
    ∫ x in U, (⟪p x + (0 * u x) • b x, ∇ φ x⟫ + (β * ⟪b x, p x⟫ + 0 * u x) * φ x) =
      (∫ x in U, ⟪p x, ∇ φ x⟫) + β * ∫ x in U, ⟪b x, p x⟫ * φ x := by
  have h1 : Integrable (fun x => ⟪p x, ∇ φ x⟫) (volume.restrict U) :=
    memLp_one_iff_integrable.1 (MemLp.of_bilin (r := 1) (fun a b => ⟪a, b⟫) 1 hp
      (hφ.memLp_gradient 2 _) continuous_inner
      (.of_forall fun x => by simpa using nnnorm_inner_le_nnnorm (𝕜 := ℝ) (p x) (∇ φ x)))
  have h2 : MemLp (fun x => ⟪b x, p x⟫) 2 (volume.restrict U) := by
    refine hp.of_le (hb.aestronglyMeasurable.inner hp.aestronglyMeasurable)
      (.of_forall fun x => (norm_inner_le_norm _ _).trans ?_)
    exact mul_le_of_le_one_left (norm_nonneg _) (hb1 x)
  have h3 : Integrable (fun x => ⟪b x, p x⟫ * φ x) (volume.restrict U) :=
    h2.integrable_mul (hφ.memLp 2 _)
  simp only [zero_mul, zero_smul, add_zero, mul_assoc]
  rw [integral_add h1 (h3.const_mul β), integral_const_mul]

/-- The Dirichlet problem of Theorem A has exactly one solution. -/
theorem uniquelySolvable_of (hD : Killed.Data.Stmt) {U : Set Plane} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {σ β : ℝ} (hσ : 0 < σ) {b : Plane → Plane} (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) {f h : Plane → ℝ} {Dh : Plane → Plane}
    (hf : MemLp f 2 (volume.restrict U)) (hh : IsH1 U h Dh) :
    UniquelySolvable U σ (fun x => β • b x) f h := by
  obtain ⟨C, hC⟩ := (hD U 0 (σ⁻¹ * β) 0 hU hUb le_rfl (.inl rfl)).1
  obtain ⟨u, p, hu, -, huniq⟩ := hC b hb hb1 (fun x => σ⁻¹ * f x) 0 h Dh (hf.const_mul _)
    MemLp.zero hh
  have key {v : Plane → ℝ} {q : Plane → Plane} (hq : MemLp q 2 (volume.restrict U))
      {φ : Plane → ℝ} (hφ : IsTest U φ) :
      (∫ x in U, (⟪q x + (0 * v x) • b x, ∇ φ x⟫ + (σ⁻¹ * β * ⟪b x, q x⟫ + 0 * v x) * φ x) =
        ∫ x in U, (σ⁻¹ * f x * φ x - ⟪(0 : Plane → Plane) x, ∇ φ x⟫)) ↔
      σ * (∫ x in U, ⟪q x, ∇ φ x⟫) + ∫ x in U, ⟪β • b x, q x⟫ * φ x = ∫ x in U, f x * φ x := by
    rw [integral_eq _ hb hb1 hq hφ]
    simp only [Pi.zero_apply, inner_zero_left, sub_zero, real_inner_smul_left, mul_assoc,
      integral_const_mul]
    constructor
    · intro h
      calc _ = σ * ((∫ x in U, ⟪q x, ∇ φ x⟫) + σ⁻¹ * (β * ∫ x in U, ⟪b x, q x⟫ * φ x)) := by
            field_simp
        _ = _ := by rw [h]; field_simp
    · intro h
      rw [← h]
      field_simp
  refine ⟨u, ⟨p, _, hu.isH1, hu.boundary, fun φ hφ => (key hu.isH1.gradMemLp hφ).1 (hu.eqn φ hφ)⟩,
    fun v ⟨q, q', hq, hq', he⟩ => (huniq v q ⟨hq, ?_, fun φ hφ => ?_⟩).1⟩
  · exact hq'.congr_ae .rfl (hq'.toIsH1.grad_unique hU (hq.sub hh))
  · exact (key hq.gradMemLp hφ).2 (he φ hφ)

/-! ### From the space of drifts to `Ω` -/

theorem ofField_ae_eq_of_drift {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Ω → Plane → Plane} {Q : ℝ} (hb : IsRandomDrift P b Q) (ω : Ω) :
    (Drift.ofField (b ω) : Plane → Plane) =ᵐ[volume] b ω :=
  Drift.ofField_ae_eq (hb.measurable.comp measurable_prodMk_left).aestronglyMeasurable
    (.of_forall (hb.bound ω))

theorem solvesDirichlet_congr {U : Set Plane} {σ : ℝ} {β β' : Plane → Plane}
    {f h u : Plane → ℝ} (hβ : β =ᵐ[volume] β') (hs : SolvesDirichlet U σ β f h u) :
    SolvesDirichlet U σ β' f h u := by
  obtain ⟨p, q, h1, h2, h3⟩ := hs
  refine ⟨p, q, h1, h2, fun φ hφ => ?_⟩
  rw [← h3 φ hφ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hβ] with x hx
  rw [hx]

/-- The estimate (1.3) for the law on the space of drifts gives (1.3) for the random drift. -/
theorem homogenizesTo_of (hL : Drift.Law.Stmt.{u}) (hD : Killed.Data.Stmt) {Ω : Type u}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : Ω → Plane → Plane}
    {Q η₀ : ℝ} {ahom : ℝ → ℝ} (hb : IsRandomDrift P b Q)
    (h : HomogenizesOn (driftLaw P b) η₀ ahom) : HomogenizesTo P b η₀ ahom := by
  obtain ⟨hm, -, -, hσ⟩ := hL Ω P b Q hb
  refine ⟨h.1, fun U hU ε hε => ?_⟩
  obtain ⟨C, hC⟩ := h.2 U hU ε hε
  refine ⟨C, fun η hη R hR => ⟨fun ω f Df h' Dh D2h hf hh => ⟨?_, ?_⟩, ?_⟩⟩
  · exact uniquelySolvable_of hD hU.isOpen hU.isBounded one_pos
      (b := fun x => b ω (R • x))
      ((hb.measurable.comp measurable_prodMk_left).comp (measurable_const_smul R))
      (fun x => hb.bound ω _) hf.memLp hh.isH1
  · have h0 : 0 < ahom η := lt_of_lt_of_le (by norm_num) (h.1 η hη).1
    have := uniquelySolvable_of hD hU.isOpen hU.isBounded h0 (b := 0) (β := 0) measurable_zero
      (fun x => by simp) hf.memLp hh.isH1
    simp only [zero_smul] at this
    exact this
  · obtain ⟨G, hG, hG1, hG2⟩ := hC η hη R hR
    refine ⟨(fun ω => Drift.ofField (b ω)) ⁻¹' G, ?_, ?_, ?_⟩
    · rw [hσ univ isOpen_univ, Drift.sigma_univ]
      exact ⟨G, hG, rfl⟩
    · rwa [driftLaw, Measure.map_apply hm hG] at hG1
    · intro ω hω f Df h' Dh D2h hf hh uR ubar h1 h2
      refine hG2 _ hω f Df h' Dh D2h hf hh uR ubar (solvesDirichlet_congr ?_ h1) h2
      have hR0 : R ≠ 0 := by linarith
      have h3 : ∀ᵐ x : Plane, (Drift.ofField (b ω)) (R • x) = b ω (R • x) := by
        have h4 := ofField_ae_eq_of_drift hb ω
        rw [EventuallyEq, ae_iff] at h4
        rw [ae_iff]
        have h5 := Measure.addHaar_preimage_smul (volume : Measure Plane) hR0
          {x | ¬ (Drift.ofField (b ω)) x = b ω x}
        rw [h4, mul_zero] at h5
        exact h5
      filter_upwards [h3] with x hx
      rw [hx]

/-- **The estimate (1.3)**, from the one on the space of drifts. -/
theorem SingleScale.proof_of (hA : Drift.SingleScale.Stmt) (hL : Drift.Law.Stmt.{u})
    (hD : Killed.Data.Stmt) : SingleScale.Stmt.{u} := by
  intro Ω _ P _ b Q hb
  have hP := (hL Ω P b Q hb).2.1
  obtain ⟨η₀, h0, ahom, h⟩ := hA (driftLaw P b) Q (hL Ω P b Q hb).2.2.1
  exact ⟨η₀, h0, ahom, homogenizesTo_of hL hD hb h⟩

/-- **Theorem B**, from Theorem B on the space of drifts and the facts on the particle. -/
theorem TheoremB.proof_of (hB : Drift.TheoremB.Stmt) (hL : Drift.Law.Stmt.{u})
    (hD : Killed.Data.Stmt) (hK : Process.ParticleKernel.Stmt.{u})
    (hR : Process.Running.Stmt.{u}) : TheoremB.Stmt.{u} := by
  intro Ω _ P _ b Q hb
  have hP := (hL Ω P b Q hb).2.1
  obtain ⟨η₀, h0, ahom, h, C, hC⟩ := hB (driftLaw P b) Q (hL Ω P b Q hb).2.2.1
  exact ⟨η₀, h0, ahom, homogenizesTo_of hL hD hb h, C, fun η hη =>
    Process.flowsTo_of hK hR hb hη.1 (hC η hη).diffusivity (hC η hη).second
      (hC η hη).coupling (hC η hη).asymptotics (hC η hη).limit⟩

end PlanarDrift
