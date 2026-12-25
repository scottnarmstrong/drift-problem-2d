module

public import PlanarDrift.Statements.Flow.Variance
import PlanarDrift.Proofs.Flow.Clusters.Independence
import PlanarDrift.Proofs.Flow.Clusters.Isolated
import PlanarDrift.Proofs.Flow.Space.MeanCorrection

/-! Target `Flow.IsolatedProduct.Stmt` (§7.10, "the difference above also vanishes if no
cluster contains elements of both chains"): the last clause of `Flow.Isolated.Stmt` for a bounded
bilinear form of two chains in place of a product of two functionals.

As `Flow.Isolated.proof_of`, with the multilinear map `X ↦ F (chain X h) (chain X h')`. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift

namespace IsolatedProduct

open FlowClusters

/-- A bounded bilinear form of two multilinear functions of different variables. -/
private theorem exists_bilin_multilinear {ι ι' : Type} {ℓ : ℕ}
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (F : E →L[ℝ] E' →L[ℝ] ℝ)
    (Φ : ContinuousMultilinearMap ℝ (fun _ : ι => Op ℓ) E)
    (Φ' : ContinuousMultilinearMap ℝ (fun _ : ι' => Op ℓ) E') :
    ∃ Ψ : ContinuousMultilinearMap ℝ (fun _ : ι ⊕ ι' => Op ℓ) ℝ,
      ∀ X, Ψ X = F (Φ (X ∘ Sum.inl)) (Φ' (X ∘ Sum.inr)) := by
  classical
  refine ⟨{ toFun := fun X => F (Φ (X ∘ Sum.inl)) (Φ' (X ∘ Sum.inr))
            map_update_add' := ?_
            map_update_smul' := ?_
            cont := (F.continuous.comp
              (Φ.cont.comp (continuous_pi fun i => continuous_apply (Sum.inl i)))).clm_apply
                (Φ'.cont.comp (continuous_pi fun i => continuous_apply (Sum.inr i))) },
    fun X => rfl⟩
  · intro dec X i x y
    rcases i with i | i
    · have h1 : ∀ x, Function.update X (Sum.inl i) x ∘ Sum.inl =
          Function.update (X ∘ Sum.inl) i x := fun x =>
        Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
      have h2 : ∀ x, Function.update X (Sum.inl i) x ∘ Sum.inr = X ∘ Sum.inr := fun x => by
        funext j; simp
      simp only [h1, h2, Φ.map_update_add, map_add, add_apply]
    · have h1 : ∀ x, Function.update X (Sum.inr i) x ∘ Sum.inr =
          Function.update (X ∘ Sum.inr) i x := fun x =>
        Function.update_comp_eq_of_injective _ Sum.inr_injective _ _
      have h2 : ∀ x, Function.update X (Sum.inr i) x ∘ Sum.inl = X ∘ Sum.inl := fun x => by
        funext j; simp
      simp only [h1, h2, Φ'.map_update_add, map_add]
  · intro dec X i a x
    rcases i with i | i
    · have h1 : ∀ x, Function.update X (Sum.inl i) x ∘ Sum.inl =
          Function.update (X ∘ Sum.inl) i x := fun x =>
        Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
      have h2 : ∀ x, Function.update X (Sum.inl i) x ∘ Sum.inr = X ∘ Sum.inr := fun x => by
        funext j; simp
      simp only [h1, h2, Φ.map_update_smul, map_smul, smul_apply]
    · have h1 : ∀ x, Function.update X (Sum.inr i) x ∘ Sum.inr =
          Function.update (X ∘ Sum.inr) i x := fun x =>
        Function.update_comp_eq_of_injective _ Sum.inr_injective _ _
      have h2 : ∀ x, Function.update X (Sum.inr i) x ∘ Sum.inl = X ∘ Sum.inl := fun x => by
        funext j; simp
      simp only [h1, h2, Φ'.map_update_smul, map_smul]

/-- The values of a multilinear function of the centred corrections are integrable. -/
private theorem integrable_value {ι : Type} [Fintype ι] {μ : Measure Drift}
    [IsProbabilityMeasure μ] {Q A : ℝ} {ℓ : ℕ} {D : Drift → Op ℓ}
    (H : Flow.MeanCorrection.Stmt) (hμ : IsDriftLaw μ Q) (hℓ : 1 ≤ ℓ) (hD : IsCorrection ℓ A D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ContinuousMultilinearMap ℝ (fun _ : ι => Op ℓ) E) (z : ι → Fin 2 → ℤ) :
    Integrable (fun b => Φ fun i => centredAt μ D b (z i)) μ := by
  refine Integrable.of_bound (Φ.cont.comp_stronglyMeasurable (stronglyMeasurable_family fun i =>
    centred_stronglyMeasurable H hμ hℓ hD (z i))).aestronglyMeasurable
    (‖Φ‖ * ∏ _i : ι, (2 * A)) (.of_forall fun b => ?_)
  exact (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ => norm_nonneg _) fun i _ => (centred_bound H hμ hℓ hD _ _).1) (norm_nonneg _))

/-- The expectation of a bilinear form of two multilinear functions factorizes if one point is far
from all others, or if no point of the first family is close to a point of the second. -/
private theorem integral_bilin {ι ι' : Type} [Fintype ι] [Fintype ι'] {μ : Measure Drift}
    [IsProbabilityMeasure μ] {Q A : ℝ} {ℓ : ℕ} {D : Drift → Op ℓ}
    (H : Flow.MeanCorrection.Stmt) (hμ : IsDriftLaw μ Q) (hℓ : 1 ≤ ℓ) (hD : IsCorrection ℓ A D)
    (F : SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ)
    (Φ : ContinuousMultilinearMap ℝ (fun _ : ι => Op ℓ) SourceSpace)
    (Φ' : ContinuousMultilinearMap ℝ (fun _ : ι' => Op ℓ) SourceSpace)
    (z : ι → Fin 2 → ℤ) (z' : ι' → Fin 2 → ℤ)
    (h : ¬NoIsolated ℓ (Sum.elim z z') ∨ ¬IsLinked ℓ z z') :
    ∫ b, F (Φ fun i => centredAt μ D b (z i)) (Φ' fun i => centredAt μ D b (z' i)) ∂μ =
      F (∫ b, Φ (fun i => centredAt μ D b (z i)) ∂μ)
        (∫ b, Φ' (fun i => centredAt μ D b (z' i)) ∂μ) := by
  obtain ⟨Ψ, hΨ⟩ := exists_bilin_multilinear F Φ Φ'
  have e : ∫ b, F (Φ fun i => centredAt μ D b (z i)) (Φ' fun i => centredAt μ D b (z' i)) ∂μ =
      ∫ b, Ψ (fun i => centredAt μ D b (Sum.elim z z' i)) ∂μ :=
    integral_congr_ae (.of_forall fun b => by
      change _ = Ψ _
      rw [hΨ]
      rfl)
  rw [e]
  rcases h with h | h
  · obtain ⟨s, hs⟩ := exists_isolated h
    rw [integral_eq_zero' H hμ hℓ hD Ψ _ hs]
    rcases s with i | i
    · rw [integral_eq_zero' H hμ hℓ hD Φ z (i₀ := i) fun j hj =>
        hs (.inl j) fun h => hj (Sum.inl_injective h), map_zero,
        zero_apply]
    · rw [integral_eq_zero' H hμ hℓ hD Φ' z' (i₀ := i) fun j hj =>
        hs (.inr j) fun h => hj (Sum.inr_injective h), map_zero]
  · unfold IsLinked at h
    push Not at h
    rw [integral_copy' H hμ hℓ hD Ψ (Sum.elim z z')
      (Sum.elim (fun _ => false) fun _ => true) ?_]
    · have h' : ∀ b b', Ψ (fun i => pairedAt μ D b b' (Sum.elim (fun _ => false) fun _ => true) i
          (Sum.elim z z' i)) = F (Φ (fun i => centredAt μ D b (z i)))
            (Φ' (fun i => centredAt μ D b' (z' i))) := fun b b' => by
        rw [hΨ]
        rfl
      simp only [h', (F _).integral_comp_comm (integrable_value H hμ hℓ hD Φ' z')]
      exact (F.flip _).integral_comp_comm (integrable_value H hμ hℓ hD Φ z)
    · rintro (i | i) (j | j) hij
      · exact absurd rfl hij
      · exact h i j
      · simp only [Sum.elim_inl, Sum.elim_inr]
        rw [norm_sub_rev]
        exact h j i
      · exact absurd rfl hij

end IsolatedProduct

open FlowClusters IsolatedProduct in
/-- **Target `Flow.IsolatedProduct`**, §7.10. -/
theorem Flow.IsolatedProduct.proof : Flow.IsolatedProduct.Stmt := by
  intro μ _ Q hμ ℓ A D hℓ hD m m' β β' F h h' z z' hz
  obtain ⟨Φ, hΦ⟩ := exists_chain_multilinear m fun j => β j (z j.castSucc - z j.succ)
  obtain ⟨Φ', hΦ'⟩ := exists_chain_multilinear m' fun j => β' j (z' j.castSucc - z' j.succ)
  have e : ∀ b, chainAt (fun _ => centredAt μ D b) β z h =
      (ContinuousLinearMap.apply ℝ SourceSpace h).compContinuousMultilinearMap Φ
        fun i => centredAt μ D b (z i) := fun b => by
    change _ = (Φ _) h
    rw [hΦ]
    rfl
  have e' : ∀ b, chainAt (fun _ => centredAt μ D b) β' z' h' =
      (ContinuousLinearMap.apply ℝ SourceSpace h').compContinuousMultilinearMap Φ'
        fun i => centredAt μ D b (z' i) := fun b => by
    change _ = (Φ' _) h'
    rw [hΦ']
    rfl
  simp only [e, e']
  exact integral_bilin Flow.MeanCorrection.proof hμ hℓ hD F _ _ z z' hz

end PlanarDrift
