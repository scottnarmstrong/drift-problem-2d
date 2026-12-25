module

public import PlanarDrift.Proofs.Flow.SixBlocks.Summable
public import PlanarDrift.Proofs.Flow.Clusters.Independence
public import PlanarDrift.Proofs.Flow.Space.MeanCorrection

/-! For `Flow.FiveBlocks.Stmt` and `Flow.SixBlocks.Stmt` (§7.6): the expectation of a chain is `𝔼'`
for a division into blocks with distances larger than `ℓ`, and `𝔼'` vanishes if one point is far
from all other points of its block. Both hold for any number of corrections and of blocks. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift

namespace FlowClusters

variable {ι : Type} [Fintype ι] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure Drift} [IsProbabilityMeasure μ] {Q A : ℝ} {ℓ : ℕ} {D : Drift → Op ℓ}

/-- An integral over independent copies, with the copy number `k` as the inner variable. -/
theorem integral_pi_split {n : ℕ} (k : Fin (n + 1)) {f : (Fin (n + 1) → Drift) → F}
    (hf : Integrable f (Measure.pi fun _ => μ)) :
    ∫ b, f b ∂(Measure.pi fun _ => μ) =
        ∫ b' : Fin n → Drift, ∫ b, f (k.insertNth b b') ∂μ ∂(Measure.pi fun _ => μ) ∧
      ∫ b, f b ∂(Measure.pi fun _ => μ) =
        ∫ b, ∫ b' : Fin n → Drift, f (k.insertNth b b') ∂(Measure.pi fun _ => μ) ∂μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) k).symm
  have h1 : Integrable (fun q : Drift × (Fin n → Drift) => f (k.insertNth q.1 q.2))
      (μ.prod (Measure.pi fun _ => μ)) := (h.integrable_comp_emb
        (MeasurableEquiv.measurableEmbedding _)).2 hf
  have h2 : ∫ b, f b ∂(Measure.pi fun _ => μ) =
      ∫ q : Drift × (Fin n → Drift), f (k.insertNth q.1 q.2) ∂(μ.prod (Measure.pi fun _ => μ)) :=
    (h.integral_comp' f).symm
  exact ⟨h2.trans (integral_prod_symm _ h1), h2.trans (integral_prod _ h1)⟩

variable (H : Flow.MeanCorrection.Stmt) (hμ : IsDriftLaw μ Q) (hℓ : 1 ≤ ℓ)
  (hD : IsCorrection ℓ A D)
include H hμ hℓ hD

theorem integrable_value {κ : Type} [Fintype κ] [DecidableEq ι]
    (Φ : ContinuousMultilinearMap ℝ (fun _ : ι => Op ℓ) F) (z : ι → Fin 2 → ℤ) (T : Finset ι)
    (E : ι → Op ℓ) (c : ι → κ) :
    Integrable (fun b : κ → Drift =>
        Φ fun i => if i ∈ T then centredAt μ D (b (c i)) (z i) else E i)
      (Measure.pi fun _ => μ) := by
  refine Integrable.of_bound (Φ.cont.comp_stronglyMeasurable (stronglyMeasurable_family fun i =>
    ?_)).aestronglyMeasurable (‖Φ‖ * ∏ i, (2 * A + ‖E i‖)) (.of_forall fun b => ?_)
  · by_cases hi : i ∈ T
    · simp only [hi, ite_true]
      exact (centred_stronglyMeasurable H hμ hℓ hD (z i)).comp_measurable
        (measurable_pi_apply (c i))
    · simp only [hi, ite_false]
      exact stronglyMeasurable_const
  · refine (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun _ _ => norm_nonneg _) fun i _ => ?_) (norm_nonneg _))
    have h1 := (centred_bound H hμ hℓ hD (b (c i)) (z i)).1
    have h2 := (norm_nonneg _).trans h1
    have h3 := norm_nonneg (E i)
    by_cases hi : i ∈ T
    · simp only [hi, ite_true]; linarith
    · simp only [hi, ite_false]; linarith

/-- Distant groups of corrections may be taken for independent copies of the drift. The operators
whose number is not in `T` are fixed. -/
theorem integral_blocks_copy [DecidableEq ι] (z : ι → Fin 2 → ℤ) : ∀ (n : ℕ)
    (Φ : ContinuousMultilinearMap ℝ (fun _ : ι => Op ℓ) F) (T : Finset ι) (E : ι → Op ℓ)
    (c : ι → Fin (n + 1)),
    (∀ i ∈ T, ∀ j ∈ T, c i ≠ c j → (ℓ : ℝ) < ‖z i - z j‖) →
    ∫ b, Φ (fun i => if i ∈ T then centredAt μ D b (z i) else E i) ∂μ =
      ∫ b : Fin (n + 1) → Drift,
        Φ (fun i => if i ∈ T then centredAt μ D (b (c i)) (z i) else E i)
          ∂(Measure.pi fun _ => μ)
  | 0, Φ, T, E, c, _ => by
    rw [← (measurePreserving_funUnique μ (Fin 1)).integral_comp'
      (g := fun b => Φ fun i => if i ∈ T then centredAt μ D b (z i) else E i)]
    refine integral_congr_ae (.of_forall fun b => ?_)
    have h (i : ι) : c i = default := @Subsingleton.elim (Fin 1) _ _ _
    simp only [h]
    rfl
  | n + 1, Φ, T, E, c, hc => by
    rw [(integral_pi_split 0 (integrable_value H hμ hℓ hD Φ z T E c)).2,
      integral_copy H hμ hℓ hD Φ z T E (fun i => decide (c i ≠ 0)) fun i hi j hj hij =>
        hc i hi j hj fun h => hij (by rw [h])]
    refine integral_congr_ae (.of_forall fun b => ?_)
    set T' := T.filter fun i => c i ≠ 0 with hT'
    set E' : ι → Op ℓ := fun i => if i ∈ T then centredAt μ D b (z i) else E i with hE'
    set c' : ι → Fin (n + 1) := fun i => if h : c i = 0 then 0 else (c i).pred h with hc'
    have ih := integral_blocks_copy z n Φ T' E' c' fun i hi j hj hij =>
      hc i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 fun h =>
        hij (by simp only [hc', h])
    dsimp only
    refine Eq.trans (integral_congr_ae (.of_forall fun b' => ?_)) (ih.trans
      (integral_congr_ae (.of_forall fun b' => ?_)))
    · dsimp only
      congr 1; funext i
      by_cases hi : i ∈ T <;> by_cases h0 : c i = 0 <;> simp [hT', hE', hi, h0]
    · dsimp only
      congr 1; funext i
      by_cases hi : i ∈ T <;> by_cases h0 : c i = 0
      · simp [hT', hE', hi, h0]
      · obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 h0
        simp [hT', hc', hi, ← hk]
      · simp [hT', hE', hi]
      · simp [hT', hE', hi]

/-- The case that no operator is fixed. -/
theorem integral_blocks_copy' {n : ℕ} (Φ : ContinuousMultilinearMap ℝ (fun _ : ι => Op ℓ) F)
    (z : ι → Fin 2 → ℤ) (c : ι → Fin (n + 1))
    (hc : ∀ i j, c i ≠ c j → (ℓ : ℝ) < ‖z i - z j‖) :
    ∫ b, Φ (fun i => centredAt μ D b (z i)) ∂μ = ∫ b : Fin (n + 1) → Drift,
      Φ (fun i => centredAt μ D (b (c i)) (z i)) ∂(Measure.pi fun _ => μ) := by
  classical
  simpa using integral_blocks_copy H hμ hℓ hD z n Φ Finset.univ (fun _ => 0) c
    fun i _ j _ h => hc i j h

/-- The expectation `𝔼'` vanishes if one correction is far from all others of its block. -/
theorem integral_blocks_eq_zero [CompleteSpace F] {n : ℕ}
    (Φ : ContinuousMultilinearMap ℝ (fun _ : ι => Op ℓ) F) (z : ι → Fin 2 → ℤ)
    (c : ι → Fin (n + 1)) {i₀ : ι} (hfar : ∀ j ≠ i₀, c j = c i₀ → (ℓ : ℝ) < ‖z i₀ - z j‖) :
    ∫ b : Fin (n + 1) → Drift, Φ (fun i => centredAt μ D (b (c i)) (z i))
      ∂(Measure.pi fun _ => μ) = 0 := by
  classical
  have h1 := integrable_value H hμ hℓ hD Φ z Finset.univ (fun _ => 0) c
  simp only [Finset.mem_univ, ite_true] at h1
  rw [(integral_pi_split (c i₀) h1).1]
  refine (integral_congr_ae (.of_forall fun b' => ?_)).trans (integral_zero _ _)
  refine Eq.trans (integral_congr_ae (.of_forall fun b => ?_))
    (integral_eq_zero H hμ hℓ hD Φ z (Finset.univ.filter fun i => c i = c i₀)
      (fun i => centredAt μ D ((c i₀).insertNth (α := fun _ => Drift) 0 b' (c i)) (z i))
      (i₀ := i₀) (by simp) fun j hj hne => hfar j hne (Finset.mem_filter.1 hj).2)
  dsimp only
  congr 1; funext i
  by_cases hi : c i = c i₀
  · simp [hi]
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hi
    simp [← hk]

end FlowClusters

namespace FlowDiff

open FlowClusters

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ} {ℓ : ℕ} {A : ℝ}
  {D : Drift → Oper ℓ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}

/-- `𝔼'` vanishes if one point is far from all other points of its block. -/
theorem meanBlocks_eq_zero (hμ : IsDriftLaw μ Q) (hℓ : 1 ≤ ℓ) (hD : IsCorrection ℓ A D) {m n : ℕ}
    (c : Fin (m + 1) → Fin (n + 1)) (p : Fin m → Fin 2 → ℤ) {i₀ : Fin (m + 1)}
    (hfar : ∀ j ≠ i₀, c j = c i₀ → (ℓ : ℝ) < ‖(Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) i₀ -
      (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) j‖) : meanBlocks μ D Rm c p = 0 := by
  set z : Fin (m + 1) → Fin 2 → ℤ := Fin.cons 0 p
  obtain ⟨Φ, hΦ⟩ := exists_chain_multilinear m fun j => Rm (z j.castSucc - z j.succ)
  refine Eq.trans (integral_congr_ae (.of_forall fun b => ?_))
    (integral_blocks_eq_zero Flow.MeanCorrection.proof hμ hℓ hD Φ z c hfar)
  exact (hΦ _).symm

/-- The expectation of a chain is `𝔼'` if the points of different blocks are far from each other. -/
theorem meanChain_eq_blocks (hμ : IsDriftLaw μ Q) (hℓ : 1 ≤ ℓ) (hD : IsCorrection ℓ A D) {m n : ℕ}
    (c : Fin (m + 1) → Fin (n + 1)) (p : Fin m → Fin 2 → ℤ)
    (hc : ∀ i j, c i ≠ c j → (ℓ : ℝ) < ‖(Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) i -
      (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) j‖) :
    meanChain μ D Rm p = meanBlocks μ D Rm c p := by
  set z : Fin (m + 1) → Fin 2 → ℤ := Fin.cons 0 p
  obtain ⟨Φ, hΦ⟩ := exists_chain_multilinear m fun j => Rm (z j.castSucc - z j.succ)
  refine Eq.trans (integral_congr_ae (.of_forall fun b => ?_))
    ((integral_blocks_copy' Flow.MeanCorrection.proof hμ hℓ hD Φ z c hc).trans
      (integral_congr_ae (.of_forall fun b => ?_)))
  · exact (hΦ _).symm
  · exact hΦ _

end FlowDiff

end PlanarDrift
