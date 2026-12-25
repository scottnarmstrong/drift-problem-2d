module

public import PlanarDrift.Proofs.Flow.Clusters.ChainBound
public import PlanarDrift.Statements.Flow.Corrections
public import PlanarDrift.Proofs.Bg.CondOp.Operator
public import PlanarDrift.Proofs.Model.SetupMaps

/-! Expectations of multilinear functions of the centred corrections (§7.5). The
corrections at two sets of points at a distance larger than `ℓ` may be taken for two independent
copies of the drift (`Bg.IndepCopy.Stmt`), and an expectation vanishes if one correction is far
from all others. In all statements some of the corrections may be replaced by fixed operators. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift.FlowClusters

/-- An operator from data to sources. -/
abbrev Op (ℓ : ℕ) : Type := LocalSpace ℓ →L[ℝ] SourceSpace

/-- A finite family of strongly measurable functions is strongly measurable. -/
theorem stronglyMeasurable_family {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [TopologicalSpace E] {X : Ω → ι → E} (h : ∀ i, StronglyMeasurable fun ω => X ω i) :
    StronglyMeasurable X := by
  classical
  refine ⟨fun n => ⟨fun ω i => (h i).approx n ω, fun v => ?_, ?_⟩, fun ω => ?_⟩
  · have : (fun ω i => (h i).approx n ω) ⁻¹' {v} = ⋂ i, (h i).approx n ⁻¹' {v i} := by
      ext ω; simp [funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun i => ((h i).approx n).measurableSet_fiber _
  · refine (Set.Finite.pi fun i => ((h i).approx n).finite_range).subset ?_
    rintro _ ⟨ω, rfl⟩ i -
    exact ⟨ω, rfl⟩
  · exact tendsto_pi_nhds.2 fun i => (h i).tendsto_approx ω

variable {ι : Type} [Fintype ι] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure Drift} [IsProbabilityMeasure μ] {Q A : ℝ} {ℓ : ℕ} {D : Drift → Op ℓ}

section one

variable (H : Flow.MeanCorrection.Stmt) (hμ : IsDriftLaw μ Q) (hℓ : 1 ≤ ℓ)
  (hD : IsCorrection ℓ A D)
include H hμ hℓ hD

theorem centred_stronglyMeasurable (z : Fin 2 → ℤ) :
    StronglyMeasurable fun b => centredAt μ D b z :=
  (((H μ Q hμ ℓ A D hℓ hD).2.1 z).1).sub stronglyMeasurable_const

theorem centred_bound (b : Drift) (z : Fin 2 → ℤ) :
    ‖centredAt μ D b z‖ ≤ 2 * A ∧ centredAt μ D b z (LocalSpace.one ℓ) = 0 :=
  have h := ((H μ Q hμ ℓ A D hℓ hD).2.1 z).2.2.1 b
  ⟨h.2.1, h.2.2.2⟩

/-- Two groups of distant corrections may be taken for two independent copies of the drift. The
operators whose number is not in `T` are fixed. -/
theorem integral_copy [DecidableEq ι] (Φ : ContinuousMultilinearMap ℝ (fun _ : ι => Op ℓ) F)
    (z : ι → Fin 2 → ℤ) (T : Finset ι) (E : ι → Op ℓ) (c : ι → Bool)
    (hc : ∀ i ∈ T, ∀ j ∈ T, c i ≠ c j → (ℓ : ℝ) < ‖z i - z j‖) :
    ∫ b, Φ (fun i => if i ∈ T then centredAt μ D b (z i) else E i) ∂μ = ∫ b, ∫ b',
      Φ (fun i => if i ∈ T then centredAt μ D (if c i then b' else b) (z i) else E i) ∂μ ∂μ := by
  obtain ⟨U, V, hU, hV, hUV, hIU, hJV⟩ := (H μ Q hμ ℓ A D hℓ hD).2.2.2
    (z '' {i | i ∈ T ∧ c i = false}) (z '' {i | i ∈ T ∧ c i = true}) (by
      rintro _ ⟨i, ⟨hi, hi'⟩, rfl⟩ _ ⟨j, ⟨hj, hj'⟩, rfl⟩
      exact hc i hi j hj (by simp [hi', hj']))
  set G : Drift × Drift → F := fun q =>
    Φ (fun i => if i ∈ T then centredAt μ D (if c i then q.2 else q.1) (z i) else E i) with hG
  have hGm : StronglyMeasurable G := by
    refine Φ.cont.comp_stronglyMeasurable (stronglyMeasurable_family fun i => ?_)
    have hs := centred_stronglyMeasurable H hμ hℓ hD (z i)
    by_cases hi : i ∈ T
    · simp only [hi, ite_true]
      cases c i
      · exact hs.comp_measurable measurable_fst
      · exact hs.comp_measurable measurable_snd
    · simp only [hi, ite_false]
      exact stronglyMeasurable_const
  have hGb : ∀ q, ‖G q‖ ≤ ‖Φ‖ * ∏ i, (2 * A + ‖E i‖) := fun q => by
    refine (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun _ _ => norm_nonneg _) fun i _ => ?_) (norm_nonneg _))
    have h1 := (centred_bound H hμ hℓ hD (if c i then q.2 else q.1) (z i)).1
    have h2 := (norm_nonneg _).trans h1
    have h3 := norm_nonneg (E i)
    by_cases hi : i ∈ T
    · simp only [hi, ite_true]; linarith
    · simp only [hi, ite_false]; linarith
  have hu := (Drift.continuous_cut hU.measurableSet).measurable
  have hv := (Drift.continuous_cut hV.measurableSet).measurable
  have key : ∀ b b', G (Drift.cut U b, Drift.cut V b') = G (b, b') := fun b b' => by
    simp only [hG]
    congr 1
    funext i
    by_cases hi : i ∈ T
    · simp only [hi, ite_true, centredAt]
      cases hci : c i
      · simp only [Bool.false_eq_true, ite_false]
        rw [hIU _ ⟨i, ⟨hi, hci⟩, rfl⟩]
      · simp only [ite_true]
        rw [hJV _ ⟨i, ⟨hi, hci⟩, rfl⟩]
    · simp only [hi, ite_false]
  have h := (Bg.IndepCopy.proof Drift Drift Drift F μ (Drift.cut U) (Drift.cut V) G hu hv
    ((IndepFun_iff_Indep _ _ _).2 hUV)
    (Integrable.of_bound (hGm.comp_measurable (hu.prodMk hv)).aestronglyMeasurable _
      (.of_forall fun b => hGb _)) hGm).2
  simp only [key] at h
  simpa only [hG, ite_self] using h

/-- An expectation vanishes if one of the corrections is far from all others. -/
theorem integral_eq_zero [CompleteSpace F] [DecidableEq ι]
    (Φ : ContinuousMultilinearMap ℝ (fun _ : ι => Op ℓ) F)
    (z : ι → Fin 2 → ℤ) (T : Finset ι) (E : ι → Op ℓ) {i₀ : ι} (hi₀ : i₀ ∈ T)
    (hfar : ∀ j ∈ T, j ≠ i₀ → (ℓ : ℝ) < ‖z i₀ - z j‖) :
    ∫ b, Φ (fun i => if i ∈ T then centredAt μ D b (z i) else E i) ∂μ = 0 := by
  rw [integral_copy H hμ hℓ hD Φ z T E (fun i => decide (i = i₀)) fun i hi j hj hij => ?_]
  · refine (integral_congr_ae (.of_forall fun b => ?_)).trans (integral_zero _ _)
    set Y : ι → Op ℓ := fun i => if i ∈ T then centredAt μ D b (z i) else E i with hY
    have h1 : ∀ b', (fun i => if i ∈ T then
        centredAt μ D (if decide (i = i₀) = true then b' else b) (z i) else E i) =
          Function.update Y i₀ (centredAt μ D b' (z i₀)) := fun b' => by
      funext i
      by_cases hi : i = i₀
      · subst hi; simp [hi₀]
      · simp [hi, hY]
    simp only [h1]
    have h2 := (H μ Q hμ ℓ A D hℓ hD).2.1 (z i₀)
    have h3 : Integrable (fun b' => centredAt μ D b' (z i₀)) μ :=
      h2.2.1.sub (integrable_const _)
    have h4 := (Φ.toContinuousLinearMap Y i₀).integral_comp_comm h3
    rw [h2.2.2.2, map_zero] at h4
    exact h4
  · by_cases h1 : i = i₀
    · subst h1
      exact hfar j hj fun h => hij (by simp [h])
    · by_cases h2 : j = i₀
      · subst h2
        rw [norm_sub_rev]
        exact hfar i hi h1
      · exact absurd (by simp [h1, h2]) hij

/-- The case that no operator is fixed. -/
theorem integral_eq_zero' [CompleteSpace F]
    (Φ : ContinuousMultilinearMap ℝ (fun _ : ι => Op ℓ) F)
    (z : ι → Fin 2 → ℤ) {i₀ : ι} (hfar : ∀ j ≠ i₀, (ℓ : ℝ) < ‖z i₀ - z j‖) :
    ∫ b, Φ (fun i => centredAt μ D b (z i)) ∂μ = 0 := by
  classical
  simpa using integral_eq_zero H hμ hℓ hD Φ z Finset.univ (fun _ => 0) (Finset.mem_univ i₀)
    fun j _ hj => hfar j hj

/-- Two groups of distant corrections; no operator is fixed. -/
theorem integral_copy' (Φ : ContinuousMultilinearMap ℝ (fun _ : ι => Op ℓ) F)
    (z : ι → Fin 2 → ℤ) (c : ι → Bool) (hc : ∀ i j, c i ≠ c j → (ℓ : ℝ) < ‖z i - z j‖) :
    ∫ b, Φ (fun i => centredAt μ D b (z i)) ∂μ =
      ∫ b, ∫ b', Φ (fun i => pairedAt μ D b b' c i (z i)) ∂μ ∂μ := by
  classical
  simpa [pairedAt] using integral_copy H hμ hℓ hD Φ z Finset.univ (fun _ => 0) c
    fun i _ j _ h => hc i j h

/-- The expectation for a pairing, §7.5, vanishes if some correction is far from all others
with the same letter. -/
theorem integral_paired_eq_zero [CompleteSpace F]
    (Φ : ContinuousMultilinearMap ℝ (fun _ : ι => Op ℓ) F)
    (z : ι → Fin 2 → ℤ) (c : ι → Bool) {i₀ : ι}
    (hfar : ∀ j ≠ i₀, c j = c i₀ → (ℓ : ℝ) < ‖z i₀ - z j‖) :
    ∫ b, ∫ b', Φ (fun i => pairedAt μ D b b' c i (z i)) ∂μ ∂μ = 0 := by
  classical
  have key : ∀ E : ι → Op ℓ, ∫ b, Φ (fun i => if i ∈ Finset.univ.filter (fun i => c i = c i₀) then
      centredAt μ D b (z i) else E i) ∂μ = 0 := fun E =>
    integral_eq_zero H hμ hℓ hD Φ z _ E (by simp) fun j hj hne =>
      hfar j hne (Finset.mem_filter.1 hj).2
  cases h : c i₀ with
  | true =>
    refine (integral_congr_ae (.of_forall fun b => ?_)).trans (integral_zero _ _)
    refine Eq.trans (integral_congr_ae (.of_forall fun b' => ?_))
      (key fun i => centredAt μ D b (z i))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, pairedAt]
    congr 1; funext i; split_ifs <;> rfl
  | false =>
    have hsm : StronglyMeasurable fun q : Drift × Drift =>
        Φ (fun i => pairedAt μ D q.1 q.2 c i (z i)) := by
      refine Φ.cont.comp_stronglyMeasurable (stronglyMeasurable_family fun i => ?_)
      have hs := centred_stronglyMeasurable H hμ hℓ hD (z i)
      unfold pairedAt
      cases c i
      · exact hs.comp_measurable measurable_fst
      · exact hs.comp_measurable measurable_snd
    have hint : Integrable (Function.uncurry fun b b' =>
        Φ (fun i => pairedAt μ D b b' c i (z i))) (μ.prod μ) := by
      refine Integrable.of_bound hsm.aestronglyMeasurable (‖Φ‖ * ∏ _i : ι, (2 * A))
        (.of_forall fun q => ?_)
      exact (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun _ _ => norm_nonneg _) fun i _ => (centred_bound H hμ hℓ hD _ _).1) (norm_nonneg _))
    rw [integral_integral_swap hint]
    refine (integral_congr_ae (.of_forall fun b' => ?_)).trans (integral_zero _ _)
    refine Eq.trans (integral_congr_ae (.of_forall fun b => ?_))
      (key fun i => centredAt μ D b' (z i))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, pairedAt]
    congr 1; funext i
    cases c i <;> simp

end one

omit [Fintype ι] in
/-- The product of two multilinear functions of different variables. -/
theorem exists_prod_multilinear {ι' : Type} {ℓ : ℕ}
    (Φ : ContinuousMultilinearMap ℝ (fun _ : ι => Op ℓ) ℝ)
    (Φ' : ContinuousMultilinearMap ℝ (fun _ : ι' => Op ℓ) ℝ) :
    ∃ Ψ : ContinuousMultilinearMap ℝ (fun _ : ι ⊕ ι' => Op ℓ) ℝ,
      ∀ X, Ψ X = Φ (X ∘ Sum.inl) * Φ' (X ∘ Sum.inr) := by
  classical
  refine ⟨{ toFun := fun X => Φ (X ∘ Sum.inl) * Φ' (X ∘ Sum.inr)
            map_update_add' := ?_
            map_update_smul' := ?_
            cont := (Φ.cont.comp (continuous_pi fun i => continuous_apply (Sum.inl i))).mul
              (Φ'.cont.comp (continuous_pi fun i => continuous_apply (Sum.inr i))) },
    fun X => rfl⟩
  · intro dec X i x y
    rcases i with i | i
    · have h1 : ∀ x, Function.update X (Sum.inl i) x ∘ Sum.inl =
          Function.update (X ∘ Sum.inl) i x := fun x =>
        Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
      have h2 : ∀ x, Function.update X (Sum.inl i) x ∘ Sum.inr = X ∘ Sum.inr := fun x => by
        funext j; simp
      simp only [h1, h2, Φ.map_update_add, add_mul]
    · have h1 : ∀ x, Function.update X (Sum.inr i) x ∘ Sum.inr =
          Function.update (X ∘ Sum.inr) i x := fun x =>
        Function.update_comp_eq_of_injective _ Sum.inr_injective _ _
      have h2 : ∀ x, Function.update X (Sum.inr i) x ∘ Sum.inl = X ∘ Sum.inl := fun x => by
        funext j; simp
      simp only [h1, h2, Φ'.map_update_add, mul_add]
  · intro dec X i a x
    rcases i with i | i
    · have h1 : ∀ x, Function.update X (Sum.inl i) x ∘ Sum.inl =
          Function.update (X ∘ Sum.inl) i x := fun x =>
        Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
      have h2 : ∀ x, Function.update X (Sum.inl i) x ∘ Sum.inr = X ∘ Sum.inr := fun x => by
        funext j; simp
      simp only [h1, h2, Φ.map_update_smul, smul_eq_mul, mul_assoc]
    · have h1 : ∀ x, Function.update X (Sum.inr i) x ∘ Sum.inr =
          Function.update (X ∘ Sum.inr) i x := fun x =>
        Function.update_comp_eq_of_injective _ Sum.inr_injective _ _
      have h2 : ∀ x, Function.update X (Sum.inr i) x ∘ Sum.inl = X ∘ Sum.inl := fun x => by
        funext j; simp
      simp only [h1, h2, Φ'.map_update_smul, smul_eq_mul, mul_left_comm]

end PlanarDrift.FlowClusters
