module

public import PlanarDrift.Proofs.Sharp.Test.FluxUnits
public import PlanarDrift.Proofs.Residual.LeadingA.Shift
public import PlanarDrift.Proofs.Residual.Tests.Completion
public import PlanarDrift.Proofs.Excess.AssemblyTiles
public import PlanarDrift.Proofs.Excess.TilesB.FluxBound
public import PlanarDrift.Proofs.Elliptic.Dual.OneScale

/-! Proof of `Sharp.Test.LocalFlux` (Section 13, Lemma 13.1, §13.1): the matrices `𝖬_z`.

The bound on the event `𝒢(□_z)` is that of `Excess.LocalFluxBound` for the central one of the `N²`
squares, with `C = 20`. The locality and the bound for every drift are `Residual.LocalMean`. For
the expectations one has `𝔼[𝖬_z] = 𝔼[1_{𝒢(□_z)} 𝖥̃(□_z)]`, and the shift of the drift by
`r₀ z ∈ ℤ²`, which preserves the law by (P1), carries `□_z` to `□_0` (`Sharp.Test.FluxUnits` for
the corrected flux defect). -/

public section

open MeasureTheory Set Filter
open scoped ENNReal
open PlanarDrift.DualAux (defect_le_excess)

namespace PlanarDrift

namespace LocalFlux

/-- The corrected flux defect of a tile on the event `𝒢(□_z)`, with the constant `20`. -/
lemma abs_fluxCell_le (hL : Excess.LocalGauge.Stmt) {S : Scales} (hη : 0 < S.η) (hr : 1 ≤ S.r₀)
    (hodd : Odd S.N) (hN : 3 ≤ S.N) (hδ : S.δ ∈ Icc (0 : ℝ) 1)
    (hσ : S.σ ∈ Icc (1 / 2 : ℝ) 2) (z : Fin 2 → ℤ) (i j : Fin 2) {b : Drift}
    (hb : b ∈ S.good z) : |S.fluxCell z b i j| ≤ 20 * S.δ := by
  have hs : 0 < S.r₀ := by linarith
  have hb : IsGoodHalo S.μ S.Q S.η S.P S.N S.δ S.r₀ (S.r₀ • latticePoint z) b := hb
  obtain ⟨m, hm⟩ := hodd
  have hN0 : (0 : ℝ) < S.N := by exact_mod_cast (by omega : 0 < S.N)
  have hN3 : (3 : ℝ) ≤ S.N := by exact_mod_cast hN
  have hm' : (S.N : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  have h1 := hb.excess fun _ => ⟨m, by omega⟩
  have e : subCentre (S.r₀ • latticePoint z) (S.N * S.r₀) S.N (fun _ => ⟨m, by omega⟩) =
      S.r₀ • latticePoint z := by
    ext i
    simp only [subCentre]
    rw [mul_div_cancel_left₀ _ hN0.ne', hm']
    ring
  rw [e] at h1
  have h2 : ∀ x ∈ openSquare (S.r₀ • latticePoint z) (3 * S.r₀),
      S.r₀ * ‖residual S.η b S.r₀ x‖ ≤ S.δ := by
    intro x hx
    have h3 : ENNReal.ofReal (S.N * S.r₀) * ‖residual S.η b S.r₀ x‖ₑ ≤ ENNReal.ofReal S.δ := by
      refine le_trans ?_ hb.residual
      gcongr
      refine le_trans ?_ le_self_add
      exact le_iSup₂ (f := fun x (_ : x ∈ openSquare (S.r₀ • latticePoint z) (S.N * S.r₀)) =>
        ‖residual S.η b S.r₀ x‖ₑ) x fun i => (hx i).trans_le (by gcongr)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff hδ.1] at h3
    refine le_trans ?_ h3
    gcongr
    nlinarith
  have h4 := TilesB.abs_corrected_le hs (hL S.η S.r₀ b hη hs _ S.r₀ hs).isCoeff
    hσ hδ.1 hδ.2 ((defect_le_excess _ _ _ _ _).trans h1)
    (TilesB.gauge_average_le hL hη hs b _ h2) i j
  have : S.fluxCell z b i j = correctedFluxDefect (openSquare (S.r₀ • latticePoint z) S.r₀)
    (density S.η b S.r₀) (stream S.η b S.r₀) S.σ i j := rfl
  rw [this]
  linarith

/-- The flux cell of `□_0` for the drift shifted by `r₀ z` is that of `□_z`. -/
lemma fluxCell_shift (hA : Gauge.Affine.Stmt) {S : Scales} (hη : 0 ≤ S.η) (hr : 0 < S.r₀)
    (z : Fin 2 → ℤ) (b : Drift) (i j : Fin 2) :
    S.fluxCell 0 (Drift.shift (S.r₀ • latticePoint z) b) i j = S.fluxCell z b i j := by
  have e0 : S.r₀ • latticePoint 0 = 0 := by ext i; simp [latticePoint]
  obtain ⟨g1, -, g3⟩ := LeadingLocal.gauge_shift hA hη hr (S.r₀ • latticePoint z) b
  have h := Sharp.Test.FluxUnits.proof (S.r₀ • latticePoint z) 0 1 S.r₀ S.σ
    (density S.η b S.r₀) (stream S.η b S.r₀) one_pos hr
  rw [smul_zero, add_zero, one_mul] at h
  simp only [Scales.fluxCell, g1, g3, e0, h]

end LocalFlux

open LocalFlux

/-- **`Sharp.Test.LocalFlux`**, from the regularity of the gauge, the measurability of `𝒢` and the
change of units of the gauge. -/
theorem Sharp.Test.LocalFlux.proof_of (hNM : Gauge.NormsMeasurable.Stmt)
    (hC : Model.Continuous.Stmt) (hG : Residual.GoodMeasurable.Stmt)
    (hL : Excess.LocalGauge.Stmt) (hA : Gauge.Affine.Stmt) : Sharp.Test.LocalFlux.Stmt := by
  refine ⟨20, by norm_num, fun S hμ hη hr hodd hN hδ hσ z i j => ?_⟩
  have hr0 : 0 < S.r₀ := by linarith
  have m1 : ∀ z, Measurable (fun b => S.fluxCell z b i j) := fun z =>
    measurable_correctedFluxDefect hNM hC hη.le hr0 _ _ i j
  have mG : ∀ z, MeasurableSet (S.good z) := fun z =>
    (hG S.μ S.Q S.η S.P S.δ S.r₀ S.N _ hη hr0).1
  have mU : ∀ z, MeasurableSet (S.haloAt z) := fun z =>
    (Norms.isOpen_openSquare _ _).measurableSet
  have b2 : ∀ z, ∀ b ∈ S.good z, |S.fluxCell z b i j| ≤ 20 * S.δ := fun z b hb =>
    abs_fluxCell_le hL hη hr hodd hN hδ hσ z i j hb
  have hB : (0 : ℝ) ≤ 20 * S.δ := mul_nonneg (by norm_num) hδ.1
  have L := fun z => Residual.LocalMean.proof ℝ S.μ (S.haloAt z) (S.good z) (mU z) (mG z)
  have e5 : ∀ z, ∫ b, S.localFlux z b i j ∂S.μ = ∫ b in S.good z, S.fluxCell z b i j ∂S.μ :=
    fun z => ((L z).2.2.2.1 _ (m1 z) (Integrable.of_bound (m1 z).aestronglyMeasurable (20 * S.δ)
      (ae_restrict_of_forall_mem (mG z) (b2 z)))).2.2
  refine ⟨m1 z, b2 z, (L z).1 _ (m1 z), (L z).2.2.1 _ _ hB (b2 z), ?_⟩
  rw [e5, e5]
  have hT := LeadingLocal.measurePreserving_shift hμ S z
  set T := Drift.shift (S.r₀ • latticePoint z) with hTd
  have e0 : S.r₀ • latticePoint 0 = 0 := by ext i; simp [latticePoint]
  have hg : T ⁻¹' S.good 0 = S.good z := by
    ext b
    have h := LeadingLocal.isGoodHalo_shift hA CG.Affine.proof (μ := S.μ) (Q := S.Q)
      (P := S.P) (δ := S.δ) hη.le hr0 (by omega : 0 < S.N) (S.r₀ • latticePoint z) b
    simpa only [Scales.good, goodHalo, mem_preimage, mem_ofPred_eq, e0] using h
  have hI := hT.restrict_preimage (mG 0)
  rw [hg] at hI
  have := integral_map (μ := S.μ.restrict (S.good z)) hI.measurable.aemeasurable
    (f := fun b => S.fluxCell 0 b i j) (m1 0).aestronglyMeasurable
  rw [hI.map_eq] at this
  rw [this]
  exact (integral_congr_ae (ae_of_all _ fun b =>
    fluxCell_shift hA hη.le hr0 z b i j)).symm

end PlanarDrift
