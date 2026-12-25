module

public import PlanarDrift.Statements.Flow.Corrections
public import PlanarDrift.Statements.Flow.Clusters
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Flow.Diffusivity.Data

/-! For `Statements/Flow/Diffusivity.lean`: expectations of chains as operators (§7.5). They
are bounded, invariant under translations, and vanish if one point is isolated; a pair of centred
corrections with a fixed operator between them has the expectation zero at a distance. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowDiff

/-- An operator from data to sources. -/
abbrev Oper (ℓ : ℝ) := LocalSpace ℓ →L[ℝ] SourceSpace

section algebra

variable {ℓ : ℝ}

theorem oscBd_chain {N : ℝ} (hN : 0 ≤ N) : ∀ {m : ℕ} {E : Fin (m + 1) → Oper ℓ}
    {β : Fin m → SourceSpace →L[ℝ] LocalSpace ℓ} {w : Fin m → ℝ}, (∀ j, OscBd (E j) N) →
    (∀ j, 0 ≤ w j) → (∀ j u, (β j u).osc ≤ w j * ‖u‖) →
      OscBd (chain m E β) (N ^ (m + 1) * ∏ j, w j)
  | 0, E, β, w, hE, _, _ => by simpa [chain] using hE 0
  | m + 1, E, β, w, hE, hw, hβ => by
      have h1 := oscBd_chain hN (m := m) (E := Fin.tail E) (β := Fin.tail β)
        (w := fun j => w j.succ) (fun j => hE j.succ) (fun j => hw j.succ) fun j => hβ j.succ
      refine ((hE 0).comp hN (hw 0) (hβ 0) h1).mono (le_of_eq ?_)
      rw [Fin.prod_univ_succ]
      ring

theorem measurable_chain {Ω : Type*} [MeasurableSpace Ω] : ∀ (m : ℕ)
    (E : Ω → Fin (m + 1) → Oper ℓ) (β : Fin m → SourceSpace →L[ℝ] LocalSpace ℓ),
    (∀ i, StronglyMeasurable fun ω => E ω i) → StronglyMeasurable fun ω => chain m (E ω) β
  | 0, _, _, h => h 0
  | m + 1, E, β, h => by
      have h1 := measurable_chain m (fun ω => Fin.tail (E ω)) (Fin.tail β) fun i => h i.succ
      have h2 : Continuous fun q : Oper ℓ × Oper ℓ => (q.1.comp (β 0)).comp q.2 :=
        (continuous_fst.clm_comp continuous_const).clm_comp continuous_snd
      exact h2.comp_stronglyMeasurable ((h 0).prodMk h1)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem integrable_of_oscBd {S : Ω → Oper ℓ} {N : ℝ} (hN : 0 ≤ N) (hm : StronglyMeasurable S)
    (h : ∀ ω, OscBd (S ω) N) : Integrable S P :=
  Integrable.of_bound hm.aestronglyMeasurable N (.of_forall fun ω => (h ω).norm_le hN)

theorem OscBd.integral {S : Ω → Oper ℓ} {N : ℝ} (hN : 0 ≤ N) (hm : StronglyMeasurable S)
    (h : ∀ ω, OscBd (S ω) N) : OscBd (∫ ω, S ω ∂P) N := fun f => by
  rw [ContinuousLinearMap.integral_apply (integrable_of_oscBd hN hm h)]
  simpa using norm_integral_le_of_norm_le_const (μ := P) (.of_forall fun ω => h ω f)

end algebra

/-- What is used about the law of the centred corrections. -/
structure Cor (μ : Measure Drift) (ℓ : ℕ) (A : ℝ) (D : Drift → Oper ℓ) : Prop where
  nonneg : 0 ≤ A
  meas : ∀ z, StronglyMeasurable fun b => centredAt μ D b z
  bound : ∀ b z, OscBd (centredAt μ D b z) (2 * A)
  shift : ∀ x : Fin 2 → ℤ, μ.map (Drift.shift (latticePoint x)) = μ ∧
    ∀ᵐ b ∂μ, ∀ z, centredAt μ D (Drift.shift (latticePoint x) b) z = centredAt μ D b (z + x)
  isolated : ∀ (m : ℕ) (β : Fin m → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (z : Fin (m + 1) → Fin 2 → ℤ), ¬NoIsolated ℓ z →
      ∫ b, chainAt (fun _ => centredAt μ D b) β z ∂μ = 0

theorem Cor.of (h1 : Flow.MeanCorrection.Stmt) (h2 : Flow.Isolated.Stmt) {μ : Measure Drift}
    [IsProbabilityMeasure μ] {Q : ℝ} (hμ : IsDriftLaw μ Q) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {A : ℝ}
    {D : Drift → Oper ℓ} (hD : IsCorrection ℓ A D) : Cor μ ℓ A D := by
  obtain ⟨-, a2, a3, -⟩ := h1 μ Q hμ ℓ A D hℓ hD
  refine ⟨(norm_nonneg _).trans (hD.norm_le 0), fun z => (a2 z).1.sub stronglyMeasurable_const,
    fun b z => .of_norm ((a2 z).2.2.1 b).2.1 ((a2 z).2.2.1 b).2.2.2, fun x => ⟨(a3 x).1, ?_⟩,
    fun m β z hz => (h2 μ Q hμ ℓ A D hℓ hD m m β β 0 0 0 0 z z).2.1 hz⟩
  filter_upwards [(a3 x).2] with b hb z
  rw [centredAt, hb z, centredAt]

namespace Cor

variable {μ : Measure Drift} {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}

theorem two_nonneg (hc : Cor μ ℓ A D) : 0 ≤ 2 * A := mul_nonneg zero_le_two hc.nonneg

theorem measurable_chainAt (hc : Cor μ ℓ A D) {m : ℕ}
    (β : Fin m → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (z : Fin (m + 1) → Fin 2 → ℤ) :
    StronglyMeasurable fun b => chainAt (fun _ => centredAt μ D b) β z :=
  measurable_chain m (fun b j => centredAt μ D b (z j)) _ fun j => hc.meas (z j)

/-- The expectation of a chain does not change under a translation of the points. -/
theorem integral_shift (hc : Cor μ ℓ A D) {m : ℕ}
    (β : Fin m → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (z : Fin (m + 1) → Fin 2 → ℤ)
    (x : Fin 2 → ℤ) : ∫ b, chainAt (fun _ => centredAt μ D b) β (fun j => z j + x) ∂μ =
      ∫ b, chainAt (fun _ => centredAt μ D b) β z ∂μ := by
  have hm : Measurable (Drift.shift (latticePoint x)) := (Drift.continuous_shift _).measurable
  have h1 := integral_map (μ := μ) hm.aemeasurable
    (f := fun b => chainAt (fun _ => centredAt μ D b) β z)
    (hc.measurable_chainAt β z).aestronglyMeasurable
  rw [(hc.shift x).1] at h1
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [(hc.shift x).2] with b hb
  simp only [chainAt, hb, add_sub_add_right_eq_sub]

/-- The expectation of two centred corrections with a fixed operator between them. -/
theorem integral_pair (hc : Cor μ ℓ A D) (X : SourceSpace →L[ℝ] LocalSpace ℓ) {x y : Fin 2 → ℤ}
    (h : ¬‖y - x‖ ≤ ℓ) :
    ∫ b, ((centredAt μ D b x).comp X).comp (centredAt μ D b y) ∂μ = 0 := by
  refine hc.isolated 1 (fun _ _ => X) ![x, y] fun hn => ?_
  obtain ⟨j, hj, hd⟩ := hn 0
  have h1 : j = 1 := Fin.eq_one_of_ne_zero j hj
  subst h1
  rw [norm_sub_rev] at hd
  exact h (by simpa using hd)

theorem measurable_pair (hc : Cor μ ℓ A D) (X : SourceSpace →L[ℝ] LocalSpace ℓ)
    (x y : Fin 2 → ℤ) :
    StronglyMeasurable fun b => ((centredAt μ D b x).comp X).comp (centredAt μ D b y) :=
  hc.measurable_chainAt (m := 1) (fun _ _ => X) ![x, y]

theorem integrable_pair [IsProbabilityMeasure μ] (hc : Cor μ ℓ A D)
    (X : SourceSpace →L[ℝ] LocalSpace ℓ)
    (x y : Fin 2 → ℤ) :
    Integrable (fun b => ((centredAt μ D b x).comp X).comp (centredAt μ D b y)) μ := by
  refine integrable_of_oscBd (N := 2 * A * ‖X‖ * (2 * A)) ?_ (hc.measurable_pair X x y) fun b =>
    (hc.bound b x).comp hc.two_nonneg (norm_nonneg X)
      (fun u => (FlowBonds.osc_le_norm _).trans (X.le_opNorm u)) (hc.bound b y)
  have := hc.two_nonneg
  positivity

/-- The operator `𝔼[𝖣'_0 𝖱̄(-y) 𝖣'_y]`, whose sum over `y` is the operator `𝖬` of the pair, does
not change under a translation. -/
theorem integral_pair_shift (hc : Cor μ ℓ A D) (X : SourceSpace →L[ℝ] LocalSpace ℓ)
    (x y z : Fin 2 → ℤ) :
    ∫ b, ((centredAt μ D b (x + z)).comp X).comp (centredAt μ D b (y + z)) ∂μ =
      ∫ b, ((centredAt μ D b x).comp X).comp (centredAt μ D b y) ∂μ := by
  have h := hc.integral_shift (m := 1) (fun _ _ => X) ![x, y] z
  have e : (fun j => (![x, y] : Fin 2 → Fin 2 → ℤ) j + z) = ![x + z, y + z] := by
    funext j; fin_cases j <;> rfl
  rw [e] at h
  exact h

/-! ### Two independent copies -/

theorem pairedAt_oscBd (hc : Cor μ ℓ A D) {ι : Type*} (c : ι → Bool) (q : Drift × Drift) (j : ι)
    (z : Fin 2 → ℤ) : OscBd (pairedAt μ D q.1 q.2 c j z) (2 * A) := hc.bound _ _

theorem measurable_pairedAt (hc : Cor μ ℓ A D) {ι : Type*} (c : ι → Bool) (j : ι)
    (z : Fin 2 → ℤ) :
    StronglyMeasurable fun q : Drift × Drift => pairedAt μ D q.1 q.2 c j z := by
  cases h : c j with
  | true =>
    have e : (fun q : Drift × Drift => pairedAt μ D q.1 q.2 c j z) =
        (fun b => centredAt μ D b z) ∘ Prod.snd := by funext q; simp [pairedAt, h]
    rw [e]
    exact (hc.meas z).comp_measurable measurable_snd
  | false =>
    have e : (fun q : Drift × Drift => pairedAt μ D q.1 q.2 c j z) =
        (fun b => centredAt μ D b z) ∘ Prod.fst := by funext q; simp [pairedAt, h]
    rw [e]
    exact (hc.meas z).comp_measurable measurable_fst

theorem measurable_paired (hc : Cor μ ℓ A D) {m : ℕ} (c : Fin (m + 1) → Bool)
    (β : Fin m → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (z : Fin (m + 1) → Fin 2 → ℤ) :
    StronglyMeasurable fun q : Drift × Drift => chainAt (pairedAt μ D q.1 q.2 c) β z :=
  measurable_chain m (fun (q : Drift × Drift) j => pairedAt μ D q.1 q.2 c j (z j)) _
    fun j => hc.measurable_pairedAt c j (z j)

end Cor

end PlanarDrift.FlowDiff
