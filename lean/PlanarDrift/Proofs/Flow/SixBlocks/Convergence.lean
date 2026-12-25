module

public import PlanarDrift.Statements.Flow.Six
public import PlanarDrift.Proofs.Flow.SixBlocks.Summable
public import PlanarDrift.Proofs.Closing.Flow1

/-! `Flow.BlocksSummable.Stmt`, §7.6: the sums over the positions in `diffusivityBlocks` converge
absolutely, and each expectation exists. From `Summable.lean` and the bounds of the mean bond. -/

public section

open MeasureTheory

namespace PlanarDrift

open FlowDiff

/-- §7.6, convergence of the sums over the positions for every division into blocks. -/
theorem Flow.BlocksSummable.proof : Flow.BlocksSummable.Stmt := by
  intro L
  obtain ⟨C₁, g₁, hg₁, H1⟩ := exists_levels Flow.MeanBond.proof Flow.MeanDot.proof
    Flow.MeanSum.proof L
  refine ⟨g₁, hg₁, fun g σ K A ℓ R D μ _ Q hg hr hR hμ hD n m c => ?_⟩
  have hℓ : 1 ≤ ℓ := by have := hr.three_le; omega
  have hK := hr.length_mem.1
  have hc := Cor.of Flow.MeanCorrection.proof Flow.Isolated.proof hμ hℓ hD
  have hT : IsMeanCorrection ℓ A (∫ d, D d ∂μ) :=
    (Flow.MeanCorrection.proof μ Q hμ ℓ A D hℓ hD).1.2
  have hl : Level (logs C₁ g) K ℓ (lawBond μ K R D) (∫ d, D d ∂μ) :=
    (H1 g σ K K A ℓ R R _ hg ⟨hr, hr, le_rfl, by linarith, hR, hR⟩ hT).fst
  refine ⟨fun p => ?_, summable_diffusivityBlocks hc hl c⟩
  obtain ⟨Φ, hΦ⟩ := hl.exists_second
    ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))
  simp only [← hΦ]
  exact Φ.integrable_comp (integrable_blocks hc hl c _)

end PlanarDrift
