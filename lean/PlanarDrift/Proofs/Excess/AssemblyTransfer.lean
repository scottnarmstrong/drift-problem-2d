module

public import PlanarDrift.Statements.Excess.Transfer

/-! Assembly of Lemma 12.3 from its three steps (§12.3). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

lemma OpNormLE.mono {A : Matrix (Fin 2) (Fin 2) ℝ} {δ δ' : ℝ} (h : OpNormLE A δ) (hδ : δ ≤ δ') :
    OpNormLE A δ' := fun p => (h p).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg p))

section

variable {ε ε' σ s r : ℝ} {x : Plane} {β e e' : Plane → Plane} {ρ k ρ' k' : Plane → ℝ}

lemma IsGaugePair.mono (h : IsGaugePair ε σ s r x β ρ k e ρ' k' e') (hε : ε ≤ ε') :
    IsGaugePair ε' σ s r x β ρ k e ρ' k' e' where
  long := h.long
  short := h.short
  excess_le := h.excess_le.trans (ENNReal.ofReal_le_ofReal hε)
  residual_short := h.residual_short.trans (ENNReal.ofReal_le_ofReal hε)
  residual_centre := h.residual_centre.trans hε
  residual_long := h.residual_long.trans (ENNReal.ofReal_le_ofReal hε)

lemma IsGaugeClose.mono (h : IsGaugeClose ε s x ρ k ρ' k') (hε : ε ≤ ε') :
    IsGaugeClose ε' s x ρ k ρ' k' where
  sup_le y hy := (h.sup_le y hy).trans hε
  ratio := h.ratio.imp fun _ hD => ⟨hD.1, hD.2.trans (ENNReal.ofReal_le_ofReal hε)⟩
  stream := h.stream.imp fun _ hD => ⟨hD.1, hD.2.trans (ENNReal.ofReal_le_ofReal hε)⟩

end

/-- Lemma 12.3 from (12.15), Step 2 and Step 3. -/
theorem Excess.Transfer.proof_of (h1 : Excess.GaugeRatio.Stmt) (h2 : Excess.DefectTransfer.Stmt)
    (h3 : Excess.CorrectedTransfer.Stmt) : Excess.Transfer.Stmt := by
  obtain ⟨C₁, -, h1⟩ := h1
  obtain ⟨C₂, ε₂, -, hε₂, h2⟩ := h2
  obtain ⟨C₃, ε₃, hC₃, hε₃, h3⟩ := h3
  set A := max 1 C₁
  set B := max 1 C₂
  have hA : 1 ≤ A := le_max_left _ _
  have hB : 1 ≤ B := le_max_left _ _
  have hAB : A ≤ B * A := le_mul_of_one_le_left (by linarith) hB
  refine ⟨max C₂ C₃ * (B * A) ^ 2, by positivity, fun K => ?_⟩
  obtain ⟨ε₁, hε₁, h1⟩ := h1 K
  refine ⟨min ε₁ (min (ε₂ / A) (ε₃ / (B * A))), by positivity, ?_⟩
  intro ε σ s r x β e e' ρ k ρ' k' hε hσ hs hsr hp hK
  have hε0 : 0 < ε := hε.1
  have e1 : ε ≤ ε₁ := hε.2.trans (min_le_left _ _)
  have e2 : A * ε ≤ ε₂ := by
    have := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have e3 : B * A * ε ≤ ε₃ := by
    have := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have le1 : ε ≤ A * ε := le_mul_of_one_le_left hε0.le hA
  have le2 : A * ε ≤ B * A * ε := mul_le_mul_of_nonneg_right hAB hε0.le
  have hc := (h1 ε σ s r x β e e' ρ k ρ' k' ⟨hε0, e1⟩ hσ hs hsr hp hK).mono
    (mul_le_mul_of_nonneg_right (le_max_right 1 C₁) hε0.le)
  have hd := h2 (A * ε) σ s r x β e e' ρ k ρ' k' ⟨by positivity, e2⟩ hσ hs hsr (hp.mono le1) hc
  have hd' : defect (openSquare x s) ρ k σ ≤ ENNReal.ofReal (B * A * ε) := by
    refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc B]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨h4, h5⟩ := h3 (B * A * ε) σ s r x β e e' ρ k ρ' k' ⟨by positivity, e3⟩ hσ hs hsr
    (hp.mono (le1.trans le2)) (hc.mono le2) hd'
  have hBA : 1 ≤ B * A := hA.trans hAB
  have hM : 0 < max C₂ C₃ := lt_max_of_lt_right hC₃
  have hsq : B * A ≤ (B * A) ^ 2 := by nlinarith
  refine ⟨hd.trans (ENNReal.ofReal_le_ofReal ?_), h4.mono ?_, h5.mono ?_⟩
  · calc C₂ * (A * ε) ≤ max C₂ C₃ * (A * ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C₂ C₃ * ((B * A) ^ 2 * ε) := by gcongr; exact hAB.trans hsq
      _ = _ := by ring
  · calc C₃ * (B * A * ε) ≤ max C₂ C₃ * (B * A * ε) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ max C₂ C₃ * ((B * A) ^ 2 * ε) := by gcongr
      _ = _ := by ring
  · calc C₃ * (B * A * ε) ^ 2 ≤ max C₂ C₃ * (B * A * ε) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring

end PlanarDrift
