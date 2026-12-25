module

public import PlanarDrift.Statements.Flow.Clusters

/-! `Flow.ChainBound.Stmt` (`x.s7.chain`, (7.16), §7.5), and the chains as continuous
multilinear functions of their corrections (§7.5: "an expectation is linear in each centered
correction"). -/

public section

open MeasureTheory Set

namespace PlanarDrift

namespace FlowClusters

/-- An operator which vanishes on constants is bounded by the distance from the constants. -/
theorem norm_apply_le_osc {ℓ : ℝ} {A : ℝ} (T : LocalSpace ℓ →L[ℝ] SourceSpace) (hA : ‖T‖ ≤ A)
    (h1 : T (LocalSpace.one ℓ) = 0) (h : LocalSpace ℓ) : ‖T h‖ ≤ A * h.osc := by
  have hA0 : 0 ≤ A := (norm_nonneg T).trans hA
  unfold LocalSpace.osc
  rw [Real.mul_iInf_of_nonneg hA0]
  refine le_ciInf fun c => ?_
  have : T h = T (h - c • LocalSpace.one ℓ) := by rw [map_sub, map_smul, h1, smul_zero, sub_zero]
  rw [this]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

/-- The bound of a chain, for given positions. -/
theorem chain_le {ℓ : ℝ} {A : ℝ} (hA : 0 ≤ A) : ∀ (m : ℕ)
    (D : Fin (m + 1) → LocalSpace ℓ →L[ℝ] SourceSpace) (β : Fin m → SourceSpace →L[ℝ] LocalSpace ℓ)
    (w : Fin m → ℝ), (∀ j, ‖D j‖ ≤ A ∧ D j (LocalSpace.one ℓ) = 0) → (∀ j, 0 ≤ w j) →
    (∀ j u, (β j u).osc ≤ w j * ‖u‖) → ∀ h, ‖chain m D β h‖ ≤ A ^ (m + 1) * (∏ j, w j) * h.osc
  | 0, D, β, w, hD, _, _, h => by
    simpa [chain] using norm_apply_le_osc (D 0) (hD 0).1 (hD 0).2 h
  | m + 1, D, β, w, hD, hw, hβ, h => by
    have ih := chain_le hA m (Fin.tail D) (Fin.tail β) (Fin.tail w) (fun j => hD j.succ)
      (fun j => hw j.succ) (fun j u => hβ j.succ u) h
    calc ‖chain (m + 1) D β h‖ ≤ A * (β 0 (chain m (Fin.tail D) (Fin.tail β) h)).osc :=
          norm_apply_le_osc (D 0) (hD 0).1 (hD 0).2 _
      _ ≤ A * (w 0 * (A ^ (m + 1) * (∏ j, Fin.tail w j) * h.osc)) := by
          gcongr
          exact (hβ 0 _).trans (mul_le_mul_of_nonneg_left ih (hw 0))
      _ = A ^ (m + 1 + 1) * (∏ j, w j) * h.osc := by
          rw [Fin.prod_univ_succ]; simp only [Fin.tail]; ring

/-- A chain is a continuous multilinear function of its corrections. -/
theorem exists_chain_multilinear {ℓ : ℝ} : ∀ (m : ℕ)
    (β : Fin m → SourceSpace →L[ℝ] LocalSpace ℓ), ∃ Φ : ContinuousMultilinearMap ℝ
      (fun _ : Fin (m + 1) => LocalSpace ℓ →L[ℝ] SourceSpace) (LocalSpace ℓ →L[ℝ] SourceSpace),
      ∀ D, Φ D = chain m D β
  | 0, _ =>
    haveI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    ⟨ContinuousMultilinearMap.ofSubsingleton ℝ _ _ 0 (.id ℝ _), fun D => rfl⟩
  | m + 1, β => by
    obtain ⟨Φ, h⟩ := exists_chain_multilinear m (Fin.tail β)
    let F : (Fin (m + 1 + 1) → LocalSpace ℓ →L[ℝ] SourceSpace) → LocalSpace ℓ →L[ℝ] SourceSpace :=
      fun D => ((D 0).comp (β 0)).comp (Φ (Fin.tail D))
    have hF : Continuous F := ((continuous_apply 0).clm_comp continuous_const).clm_comp
      (Φ.cont.comp (continuous_pi fun j => continuous_apply j.succ))
    refine ⟨{ toFun := F, map_update_add' := ?_, map_update_smul' := ?_, cont := hF },
      fun D => ?_⟩
    · intro dec D i x y
      obtain rfl : dec = instDecidableEqFin _ := Subsingleton.elim _ _
      induction i using Fin.cases with
      | zero =>
        simp only [F, Function.update_self, Fin.tail_update_zero, ContinuousLinearMap.add_comp]
      | succ i =>
        have h0 : ∀ X, Function.update D i.succ X 0 = D 0 := fun X =>
          Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
        simp only [F, Fin.tail_update_succ, h0, Φ.map_update_add, ContinuousLinearMap.comp_add]
    · intro dec D i c x
      obtain rfl : dec = instDecidableEqFin _ := Subsingleton.elim _ _
      induction i using Fin.cases with
      | zero =>
        simp only [F, Function.update_self, Fin.tail_update_zero, ContinuousLinearMap.smul_comp]
      | succ i =>
        have h0 : ∀ X, Function.update D i.succ X 0 = D 0 := fun X =>
          Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
        simp only [F, Fin.tail_update_succ, h0, Φ.map_update_smul, ContinuousLinearMap.comp_smul]
    · change F D = _
      simp only [F, h]
      rfl

end FlowClusters

/-- `x.s7.chain`, (7.16), §7.5. -/
theorem Flow.ChainBound.proof : Flow.ChainBound.Stmt := by
  intro ℓ m A D β w hA hD hw hβ z h
  exact FlowClusters.chain_le hA m _ _ (fun j => w j (z j.castSucc - z j.succ)) (fun j => hD j _)
    (fun j => hw j _) (fun j u => hβ j _ u) h

end PlanarDrift
