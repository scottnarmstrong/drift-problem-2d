module

public import PlanarDrift.Statements.Bg.ProbMean
public import PlanarDrift.Proofs.Bg.Mean.Cells

/-! Target `Bg.MeanExchange.Stmt` of node `b.stationary.mean`, §12.4: for a kernel which is
invariant under simultaneous lattice translations of both variables, `x` over a cell and `y` over
the plane can be exchanged with `y` over a cell and `x` over the plane. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

theorem Bg.MeanExchange.proof : Bg.MeanExchange.Stmt := by
  intro H hH hper
  set C := unitCell with hC
  have hsplit : ∀ f : Plane → ℝ≥0∞, ∫⁻ y, f y = ∑' k, ∫⁻ y in BgMean.cellAt k, f y := by
    intro f
    rw [← lintegral_iUnion BgMean.measurableSet_cellAt BgMean.pairwise_disjoint_cellAt,
      BgMean.iUnion_cellAt, setLIntegral_univ]
  have htrans : ∀ (f : Plane → ℝ≥0∞) (k : Fin 2 → ℤ),
      ∫⁻ y in BgMean.cellAt k, f y = ∫⁻ y in C, f (y + latticePoint k) := by
    intro f k
    have h := (measurePreserving_add_right volume (latticePoint k)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight (latticePoint k)).measurableEmbedding f (BgMean.cellAt k)
    rw [BgMean.preimage_add_cellAt] at h
    exact h.symm
  have hneg : ∀ k : Fin 2 → ℤ, latticePoint (-k) = -latticePoint k := by
    intro k
    ext i
    simp [latticePoint]
  -- invariance moves the translation from the second variable to the first one
  have hshift : ∀ k : Fin 2 → ℤ,
      ∫⁻ x in C, ∫⁻ y in C, H (x, y + latticePoint k)
        = ∫⁻ x in C, ∫⁻ y in C, H (x - latticePoint k, y) := by
    intro k
    have hmp : MeasurePreserving (Prod.map id (fun y : Plane => y + latticePoint k))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id (volume : Measure Plane)).prod
        (measurePreserving_add_right (volume : Measure Plane) (latticePoint k))
    have hae : ∀ᵐ q ∂(volume.prod volume : Measure (Plane × Plane)),
        H (q.1, q.2 + latticePoint k) = H (q.1 - latticePoint k, q.2) := by
      filter_upwards [hmp.quasiMeasurePreserving.ae (hper (-k))] with q hq
      have hq' : H (q.1 + latticePoint (-k), q.2 + latticePoint k + latticePoint (-k))
          = H (q.1, q.2 + latticePoint k) := hq
      rw [hneg, add_neg_cancel_right, ← sub_eq_add_neg] at hq'
      exact hq'.symm
    rw [lintegral_lintegral (μ := volume.restrict C) (ν := volume.restrict C)
        (f := fun x y => H (x, y + latticePoint k)) (by fun_prop),
      lintegral_lintegral (μ := volume.restrict C) (ν := volume.restrict C)
        (f := fun x y => H (x - latticePoint k, y)) (by fun_prop), Measure.prod_restrict]
    exact lintegral_congr_ae (ae_restrict_of_ae hae)
  have hmeas : ∀ k : Fin 2 → ℤ,
      AEMeasurable (fun x => ∫⁻ y in C, H (x, y + latticePoint k)) (volume.restrict C) := by
    intro k
    exact (Measurable.lintegral_prod_right' (f := fun q : Plane × Plane =>
      H (q.1, q.2 + latticePoint k)) (by fun_prop)).aemeasurable
  have hmeas' : ∀ k : Fin 2 → ℤ,
      AEMeasurable (fun y => ∫⁻ x in BgMean.cellAt k, H (x, y)) (volume.restrict C) := by
    intro k
    exact (Measurable.lintegral_prod_left' (f := H) hH).aemeasurable
  calc ∫⁻ x in C, ∫⁻ y, H (x, y)
      = ∫⁻ x in C, ∑' k, ∫⁻ y in C, H (x, y + latticePoint k) := by
        refine lintegral_congr fun x => ?_
        rw [hsplit]
        exact tsum_congr fun k => htrans _ k
    _ = ∑' k, ∫⁻ x in C, ∫⁻ y in C, H (x, y + latticePoint k) := lintegral_tsum hmeas
    _ = ∑' k : Fin 2 → ℤ, ∫⁻ y in C, ∫⁻ x in BgMean.cellAt (-k), H (x, y) := by
        refine tsum_congr fun k => ?_
        rw [hshift, lintegral_lintegral_swap (μ := volume.restrict C)
          (ν := volume.restrict C) (by
            change AEMeasurable (fun q : Plane × Plane => H (q.1 - latticePoint k, q.2)) _
            fun_prop)]
        refine lintegral_congr fun y => ?_
        rw [htrans (fun x => H (x, y))]
        simp only [hneg, ← sub_eq_add_neg]
    _ = ∑' k : Fin 2 → ℤ, ∫⁻ y in C, ∫⁻ x in BgMean.cellAt k, H (x, y) :=
        (Equiv.neg (Fin 2 → ℤ)).tsum_eq fun k => ∫⁻ y in C, ∫⁻ x in BgMean.cellAt k, H (x, y)
    _ = ∫⁻ y in C, ∑' k, ∫⁻ x in BgMean.cellAt k, H (x, y) := (lintegral_tsum hmeas').symm
    _ = ∫⁻ y in C, ∫⁻ x, H (x, y) :=
        lintegral_congr fun y => (hsplit fun x => H (x, y)).symm

end PlanarDrift
