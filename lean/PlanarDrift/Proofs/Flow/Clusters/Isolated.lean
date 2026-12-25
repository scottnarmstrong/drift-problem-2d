module

public import PlanarDrift.Proofs.Flow.Clusters.Independence

/-! `Flow.Isolated.Stmt` (`u.s7.isolated`, §7.5), from `Flow.MeanCorrection.Stmt`: the values
of chains as multilinear functions of the corrections, their covariances, and the two cases in
which these vanish. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift

namespace FlowClusters

/-- The value of a chain as a multilinear function of its corrections. -/
theorem exists_value_multilinear {ℓ m : ℕ}
    (β : Fin m → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (ν : SourceSpace →L[ℝ] ℝ) (h : LocalSpace ℓ) (z : Fin (m + 1) → Fin 2 → ℤ) :
    ∃ Φ : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Op ℓ) ℝ,
      ∀ X, Φ X = ν (chain m X (fun j => β j (z j.castSucc - z j.succ)) h) := by
  obtain ⟨Φ, hΦ⟩ := exists_chain_multilinear m fun j => β j (z j.castSucc - z j.succ)
  refine ⟨(ν.comp (ContinuousLinearMap.apply ℝ SourceSpace h)).compContinuousMultilinearMap Φ,
    fun X => ?_⟩
  rw [← hΦ]
  rfl

section cov

variable {ι ι' : Type} [Fintype ι] [Fintype ι']
  {μ : Measure Drift} [IsProbabilityMeasure μ] {Q A : ℝ} {ℓ : ℕ} {D : Drift → Op ℓ}
  (H : Flow.MeanCorrection.Stmt) (hμ : IsDriftLaw μ Q) (hℓ : 1 ≤ ℓ) (hD : IsCorrection ℓ A D)
  (Φ : ContinuousMultilinearMap ℝ (fun _ : ι => Op ℓ) ℝ)
  (Φ' : ContinuousMultilinearMap ℝ (fun _ : ι' => Op ℓ) ℝ)
  (z : ι → Fin 2 → ℤ) (z' : ι' → Fin 2 → ℤ)
include H hμ hℓ hD

/-- The values are bounded random variables. -/
theorem memLp_value : MemLp (fun b => Φ fun i => centredAt μ D b (z i)) 2 μ := by
  refine MemLp.of_bound (Φ.cont.comp_stronglyMeasurable (stronglyMeasurable_family fun i =>
    centred_stronglyMeasurable H hμ hℓ hD (z i))).aestronglyMeasurable
    (‖Φ‖ * ∏ _i : ι, (2 * A)) (.of_forall fun b => ?_)
  exact (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ => norm_nonneg _) fun i _ => (centred_bound H hμ hℓ hD _ _).1) (norm_nonneg _))

theorem cov_eq {Ψ : ContinuousMultilinearMap ℝ (fun _ : ι ⊕ ι' => Op ℓ) ℝ}
    (hΨ : ∀ X, Ψ X = Φ (X ∘ Sum.inl) * Φ' (X ∘ Sum.inr)) :
    cov[fun b => Φ fun i => centredAt μ D b (z i), fun b => Φ' fun i => centredAt μ D b (z' i); μ] =
      ∫ b, Ψ (fun i => centredAt μ D b (Sum.elim z z' i)) ∂μ -
        (∫ b, Φ (fun i => centredAt μ D b (z i)) ∂μ) *
          ∫ b, Φ' (fun i => centredAt μ D b (z' i)) ∂μ := by
  rw [covariance_eq_sub (memLp_value H hμ hℓ hD Φ z) (memLp_value H hμ hℓ hD Φ' z')]
  simp only [hΨ]
  rfl

/-- The covariance vanishes if no point of the first chain is close to a point of the second. -/
theorem cov_eq_zero_of_not_linked (hl : ∀ i i', (ℓ : ℝ) < ‖z i - z' i'‖) :
    cov[fun b => Φ fun i => centredAt μ D b (z i),
      fun b => Φ' fun i => centredAt μ D b (z' i); μ] = 0 := by
  obtain ⟨Ψ, hΨ⟩ := exists_prod_multilinear Φ Φ'
  rw [cov_eq H hμ hℓ hD Φ Φ' z z' hΨ, integral_copy' H hμ hℓ hD Ψ (Sum.elim z z')
    (Sum.elim (fun _ => false) fun _ => true) ?_, sub_eq_zero]
  · have h : ∀ b b', Ψ (fun i => pairedAt μ D b b' (Sum.elim (fun _ => false) fun _ => true) i
        (Sum.elim z z' i)) = Φ (fun i => centredAt μ D b (z i)) *
          Φ' (fun i => centredAt μ D b' (z' i)) := fun b b' => by
      rw [hΨ]
      rfl
    simp only [h, integral_const_mul, integral_mul_const]
  · rintro (i | i) (j | j) hij
    · exact absurd rfl hij
    · exact hl i j
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [norm_sub_rev]
      exact hl j i
    · exact absurd rfl hij

/-- The covariance vanishes if one point is far from all others. -/
theorem cov_eq_zero_of_isolated {s : ι ⊕ ι'}
    (hs : ∀ j ≠ s, (ℓ : ℝ) < ‖Sum.elim z z' s - Sum.elim z z' j‖) :
    cov[fun b => Φ fun i => centredAt μ D b (z i),
      fun b => Φ' fun i => centredAt μ D b (z' i); μ] = 0 := by
  obtain ⟨Ψ, hΨ⟩ := exists_prod_multilinear Φ Φ'
  rw [cov_eq H hμ hℓ hD Φ Φ' z z' hΨ, integral_eq_zero' H hμ hℓ hD Ψ _ hs, zero_sub, neg_eq_zero]
  rcases s with i | i
  · rw [integral_eq_zero' H hμ hℓ hD Φ z (i₀ := i) fun j hj =>
      hs (.inl j) fun h => hj (Sum.inl_injective h), zero_mul]
  · rw [integral_eq_zero' H hμ hℓ hD Φ' z' (i₀ := i) fun j hj =>
      hs (.inr j) fun h => hj (Sum.inr_injective h), mul_zero]

end cov

theorem exists_isolated {ι : Type*} {ℓ : ℕ} {z : ι → Fin 2 → ℤ} (h : ¬NoIsolated ℓ z) :
    ∃ i, ∀ j ≠ i, (ℓ : ℝ) < ‖z i - z j‖ := by
  unfold NoIsolated at h
  push Not at h
  exact h

end FlowClusters

open FlowClusters

/-- `u.s7.isolated`, §7.5. -/
theorem Flow.Isolated.proof_of (H : Flow.MeanCorrection.Stmt) : Flow.Isolated.Stmt := by
  intro μ _ Q hμ ℓ A D hℓ hD m m' β β' ν ν' h h' z z'
  obtain ⟨Φ, hΦ⟩ := exists_chain_multilinear m fun j => β j (z j.castSucc - z j.succ)
  obtain ⟨Φ₁, h₁⟩ := exists_value_multilinear β ν h z
  obtain ⟨Φ₂, h₂⟩ := exists_value_multilinear β' ν' h' z'
  have e : ∀ b, chainAt (fun _ => centredAt μ D b) β z = Φ fun i => centredAt μ D b (z i) :=
    fun b => (hΦ _).symm
  have e₁ : ∀ b, ν (chainAt (fun _ => centredAt μ D b) β z h) =
      Φ₁ fun i => centredAt μ D b (z i) := fun b => (h₁ _).symm
  have e₂ : ∀ b, ν' (chainAt (fun _ => centredAt μ D b) β' z' h') =
      Φ₂ fun i => centredAt μ D b (z' i) := fun b => (h₂ _).symm
  simp only [e₁, e₂]
  simp only [e]
  refine ⟨Φ.cont.comp_stronglyMeasurable (stronglyMeasurable_family fun i =>
    centred_stronglyMeasurable H hμ hℓ hD (z i)), fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨i, hi⟩ := exists_isolated hz
    exact integral_eq_zero' H hμ hℓ hD Φ z hi
  · rcases hz with hz | hz
    · obtain ⟨s, hs⟩ := exists_isolated hz
      exact cov_eq_zero_of_isolated H hμ hℓ hD Φ₁ Φ₂ z z' hs
    · unfold IsLinked at hz
      push Not at hz
      exact cov_eq_zero_of_not_linked H hμ hℓ hD Φ₁ Φ₂ z z' hz

end PlanarDrift
