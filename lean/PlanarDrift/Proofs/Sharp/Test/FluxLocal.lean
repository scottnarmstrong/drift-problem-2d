module

public import PlanarDrift.Statements.Residual.Completion
public import PlanarDrift.Statements.Sharp.TestFlux
import PlanarDrift.Proofs.Excess.AssemblyTiles
import PlanarDrift.Proofs.Residual.Large.Cell
import PlanarDrift.Proofs.Residual.LeadingA.Field
import PlanarDrift.Proofs.Residual.Tests.Completion

/-! `Sharp.Test.FluxLocal`, §13.1 in Step 2 of Lemma 13.1: the corrected flux defect of a good
tile is equal to its local conditional expectation up to `C δ²`. For a completion `d` of the tile,
`Sharp.Test.FluxCompletion` compares the two flux defects; the bound passes to the average over the
completions, and the conditional probability of the complement of `𝒢(□_z)` is at most
`g_{r₀}² ≤ δ`. -/

public section

open MeasureTheory Set

namespace PlanarDrift

theorem Sharp.Test.FluxLocal.proof_of (hFC : Sharp.Test.FluxCompletion.Stmt)
    (hLF : Sharp.Test.LocalFlux.Stmt) (hGM : Residual.GoodMeasurable.Stmt) :
    Sharp.Test.FluxLocal.Stmt := by
  obtain ⟨C₁, hC₁, hFC⟩ := hFC
  obtain ⟨C₂, hC₂, hLF⟩ := hLF
  refine ⟨C₁ + C₂, by linarith only [hC₁, hC₂], fun P hP => ?_⟩
  obtain ⟨ε₀, hε₀, hFC⟩ := hFC P hP
  refine ⟨ε₀, hε₀, fun S hSP hμ hη hr hodd hN hδ hδ1 hNδ hσ hg hg1 hCδ hgδ => ?_⟩
  subst hSP
  have := S.isProbabilityMeasure
  have hr0 : 0 < S.r₀ := zero_lt_one.trans_le hr
  have hC₁δ : C₁ * S.δ ≤ coupling S.η S.Q S.r₀ ^ (2 / 5 : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [hC₂]) hδ.le).trans hCδ
  have hagree : ∀ᵐ b ∂S.μ, ∀ z, ∀ᵐ d ∂Drift.condLaw S.μ (S.haloAt z) (Drift.cut (S.haloAt z) b),
      Drift.AgreeOn (S.haloAt z) b d :=
    ae_all_iff.2 fun z => (Residual.CompletionExists.proof S.μ).1 _
      (LeadingLocal.measurableSet_haloAt S z)
  filter_upwards [hagree] with b hag z hb hloc i j
  obtain ⟨hmeas, hbound, -⟩ := hLF S hμ hη hr hodd hN ⟨hδ.le, hδ1⟩ hσ z i j
  have h := ResLarge.average_compare Residual.CompletionAverage.proof (μ := S.μ)
    (U := S.haloAt z) (b := b) (G := S.good z) (F := fun d => S.fluxCell z d i j)
    (Φ := S.fluxCell z b i j) (ε := C₁ * S.δ ^ 2) (Ψ := C₂ * S.δ)
    (v := coupling S.η S.Q S.r₀ ^ 2) (hag z)
    (hGM S.μ S.Q S.η S.P S.δ S.r₀ S.N _ hη hr0).1 hmeas (sq_nonneg _)
    (pow_lt_one₀ hg.le hg1 two_ne_zero) (by positivity) hloc
    (fun d hd hbd => (hFC S.μ S.Q S.η S.δ S.r₀ S.N _ b d hη hr0 hodd hN hδ hNδ hσ hg hg1.le hC₁δ
      hb ⟨hbd, hd⟩).2.entry i j)
    fun _ _ _ => hbound b hb
  have h2 : coupling S.η S.Q S.r₀ ^ 2 * (C₂ * S.δ) ≤ S.δ * (C₂ * S.δ) :=
    mul_le_mul_of_nonneg_right hgδ (by positivity)
  exact h.trans (by linarith only [h2])

end PlanarDrift
