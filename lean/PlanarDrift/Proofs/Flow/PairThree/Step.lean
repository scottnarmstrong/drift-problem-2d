module

public import PlanarDrift.Statements.Flow.ThreeShort
public import PlanarDrift.Proofs.Closing.Flow1

/-! `Flow.TripleStep.Stmt` (§7.6): the term of the expansion of the diffusivity with three
corrections. They form one cluster, so `FlowDiff.exists_term_near` applies, and the three factors
`2A ≤ 2Λε` give `ε³`. -/

public section

open MeasureTheory Set

namespace PlanarDrift

open FlowDiff in
theorem Flow.TripleStep.proof : Flow.TripleStep.Stmt := by
  intro L
  obtain ⟨C₁, g₁, hg₁, H1⟩ := exists_levels Flow.MeanBond.proof Flow.MeanDot.proof
    Flow.MeanSum.proof L
  obtain ⟨B, hB, N⟩ := exists_term_near
  obtain ⟨C, hC⟩ : LogBd fun g => B * logs C₁ g ^ 11 * (2 * logs L g) ^ 3 :=
    ((LogBd.const hB).mul ((LogBd.logs C₁).pow 11)).mul
      (((LogBd.const zero_le_two).mul (LogBd.logs L)).pow 3)
  refine ⟨C, g₁, hg₁, fun g σ K K' A ℓ R R' D μ _ Q hg h hμ hD => ?_⟩
  have hgm := h.range.g_mem
  have hℓ : 1 ≤ ℓ := by have := h.range.three_le; omega
  have hc := Cor.of Flow.MeanCorrection.proof Flow.Isolated.proof hμ hℓ hD
  have hl := H1 g σ K K' A ℓ R R' _ hg h (Flow.MeanCorrection.proof μ Q hμ ℓ A D hℓ hD).1.2
  obtain ⟨hε, hε1⟩ := eps_mem hgm
  have hF := (hC g hgm).2
  have hAl := h.range.size_le
  have p2 : 0 ≤ logs L g := logs_nonneg hgm.1 hgm.2.le
  have hG := hl.fst.one_le
  have hA := hc.two_nonneg
  set ε := g ^ (49 / 100 : ℝ)
  set l := logs L g
  set G := logs C₁ g
  set Λ := logs C g
  have hG0 : 0 ≤ G := by linarith
  have hA2 : 2 * A ≤ 2 * l * ε := by linarith
  have e1 : (2 * A) ^ (2 + 1) * G ^ 2 ≤ (2 * l) ^ 3 * ε ^ 3 * G ^ 2 := by
    rw [← mul_pow (2 * l)]
    gcongr
  obtain ⟨n1, n2⟩ := N hc hε1 hl 2 le_rfl
  constructor
  · refine n1.trans ?_
    calc _ ≤ B * G ^ 7 * ((2 * l) ^ 3 * ε ^ 3 * G ^ 2) := by gcongr
      _ = B * G ^ 9 * (2 * l) ^ 3 * ε ^ 3 := by ring
      _ ≤ B * G ^ 11 * (2 * l) ^ 3 * ε ^ 3 := by
        gcongr
        · norm_num
      _ ≤ Λ * ε ^ 3 := by gcongr
  · refine n2.trans ?_
    calc _ ≤ B * G ^ 9 * ((2 * l) ^ 3 * ε ^ 3 * G ^ 2) * (K ^ 2)⁻¹ := by gcongr
      _ = B * G ^ 11 * (2 * l) ^ 3 * ε ^ 3 * (K ^ 2)⁻¹ := by ring
      _ ≤ Λ * ε ^ 3 * (K ^ 2)⁻¹ := by gcongr

end PlanarDrift
