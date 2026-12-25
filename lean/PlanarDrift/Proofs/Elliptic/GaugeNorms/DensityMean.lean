module

public import PlanarDrift.Statements.Elliptic.Gauge
public import PlanarDrift.Statements.Model.Continuity
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Model.SetupResolvent
import PlanarDrift.Proofs.Bg.Mean.Cells

/-! `Gauge.DensityMean` (`u.DENS.mean`, §3.1): the expectation of `ρ_r` has average one over a unit
cell. By duality the integral of `ρ_r` over the cell is `∫ 𝖯_r(x, [0,1)²) dx`; divide the plane into
the cells `z + [0,1)²`, shift the drift by `z`, use (P1), and sum the masses over `z`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace GaugeNorms

/-- The cell `[0,1)² - z`. -/
private def tile (z : Fin 2 → ℤ) : Set Plane := (fun x => latticePoint z + x) ⁻¹' unitCell

private lemma measurableSet_tile (z : Fin 2 → ℤ) : MeasurableSet (tile z) :=
  measurable_const_add _ BgMean.measurableSet_unitCell

private lemma iUnion_tile : ⋃ z, tile z = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨fun i => -⌊x i⌋, fun i => ?_⟩
  simp only [latticePoint, PiLp.add_apply, Int.cast_neg]
  constructor
  · linarith [Int.floor_le (x i)]
  · linarith [Int.lt_floor_add_one (x i)]

private lemma disjoint_tile : Pairwise (Function.onFun Disjoint tile) := by
  intro z w hzw
  refine Set.disjoint_left.2 fun x hz hw => hzw (funext fun i => ?_)
  have h1 := hz i
  have h2 := hw i
  simp only [latticePoint, PiLp.add_apply] at h1 h2
  have a : (z i : ℝ) < w i + 1 := by linarith [h1.2, h2.1]
  have b : (w i : ℝ) < z i + 1 := by linarith [h1.1, h2.2]
  have a' : z i < w i + 1 := by exact_mod_cast a
  have b' : w i < z i + 1 := by exact_mod_cast b
  omega

/-- The integral over the plane, cell by cell. -/
private lemma lintegral_tiles (g : Plane → ℝ≥0∞) :
    ∫⁻ x, g x = ∑' z : Fin 2 → ℤ, ∫⁻ x in unitCell, g (x - latticePoint z) := by
  rw [← setLIntegral_univ, ← iUnion_tile, lintegral_iUnion measurableSet_tile disjoint_tile]
  refine tsum_congr fun z => ?_
  have h := (measurePreserving_add_left volume (latticePoint z)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft (latticePoint z)) (fun x => g (x - latticePoint z)) unitCell
  simp only [add_sub_cancel_left] at h
  exact h

/-- The resolvent of the shifted drift. -/
private lemma law_shift (hA : Resolvent.Affine.Stmt) {η r : ℝ} (hr : 0 < r) (b : Drift)
    (z x : Plane) {S : Set Plane} (hS : MeasurableSet S) :
    resolventLaw η b r (z + x) S =
      resolventLaw η (Drift.shift z b) r x ((fun y => z + y) ⁻¹' S) := by
  have h := (hA η r 1 b _ (LinearIsometryEquiv.refl ℝ Plane) z hr one_pos b.measurable_coe
    b.norm_value_le rfl).2 x
  simp only [LinearIsometryEquiv.coe_refl, id_eq, one_smul, one_mul, div_one] at h
  replace h : resolventLaw η b r (z + x) =
    (resolventLaw η (fun y => b (z + y)) r x).map fun y => z + y := h
  have e : (fun y => b (z + y)) =ᵐ[volume] (Drift.shift z b : Plane → Plane) := by
    filter_upwards [Drift.shift_ae_eq b z] with y hy
    rw [hy, add_comm]
  rw [h, resolventLaw_congr e, Measure.map_apply (measurable_const_add z) hS]

/-- The mass of a set is measurable in the realization and the starting point. -/
private lemma measurable_law (hM : Model.Measurable.Stmt.{0}) {Ω : Type} [MeasurableSpace Ω]
    {b : Ω → Plane → Plane} (hb : Measurable (Function.uncurry b)) (hb1 : ∀ ω x, ‖b ω x‖ ≤ 1)
    {η r : ℝ} (hr : 0 < r) {S : Set Plane} (hS : MeasurableSet S) :
    Measurable fun q : Ω × Plane => resolventLaw η (b q.1) r q.2 S := by
  have h := (hM Ω b η (r ^ 2)⁻¹ hb hb1).1 (by positivity)
  have h1 : Measurable fun q : (Ω × Plane) × Plane =>
      greenDensity η (b q.1.1) (r ^ 2)⁻¹ q.1.2 q.2 := by
    have h0 : Measurable fun q : (Ω × Plane) × Plane => (q.1.1, q.1.2, q.2) := by fun_prop
    exact h.comp h0
  have h2 := (h1.lintegral_prod_right' (ν := volume.restrict S)).const_mul
    (ENNReal.ofReal (r ^ 2)⁻¹)
  have e : ∀ q : Ω × Plane, resolventLaw η (b q.1) r q.2 S = ENNReal.ofReal (r ^ 2)⁻¹ *
      ∫⁻ y in S, greenDensity η (b q.1) (r ^ 2)⁻¹ q.2 y := fun q => by
    rw [resolventLaw, Measure.smul_apply, green, withDensity_apply _ hS, smul_eq_mul]
  simp only [e]
  exact h2

/-- For a stationary family of probability kernels the masses of all tiles add up to one. -/
private lemma sum_tiles {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : (Fin 2 → ℤ) → Ω → Ω} (hT : ∀ z, Measurable (T z)) (hinv : ∀ z, μ.map (T z) = μ)
    {K : Ω → Plane → Measure Plane} (hK : ∀ ω x, K ω x univ = 1)
    (hm : ∀ z, Measurable fun q : Ω × Plane => K q.1 q.2 (tile z)) :
    ∫⁻ ω, ∑' z, (∫⁻ x in unitCell, K (T (-z) ω) x (tile (-z))) ∂μ = 1 := by
  have h2 : ∀ z, Measurable fun q : Ω × Plane => K (T z q.1) q.2 (tile z) := fun z =>
    (hm z).comp (((hT z).comp measurable_fst).prodMk measurable_snd)
  rw [lintegral_tsum fun z => ((h2 (-z)).lintegral_prod_right'
    (ν := volume.restrict unitCell)).aemeasurable]
  have hx : ∀ z (x : Plane), Measurable fun ω => K ω x (tile z) := fun z x =>
    (hm z).comp (measurable_id.prodMk measurable_const)
  have h3 : ∀ z, ∫⁻ ω, (∫⁻ x in unitCell, K (T z ω) x (tile z)) ∂μ =
      ∫⁻ x in unitCell, ∫⁻ ω, K ω x (tile z) ∂μ := fun z => by
    rw [lintegral_lintegral_swap (h2 z).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_map (μ := μ) (hx z x) (hT z), hinv z]
  simp only [h3]
  have h6 := (Equiv.neg (Fin 2 → ℤ)).tsum_eq
    fun z => ∫⁻ x in unitCell, ∫⁻ ω, K ω x (tile z) ∂μ
  simp only [Equiv.neg_apply] at h6
  rw [h6]
  have hs : ∀ x ω, ∑' z, K ω x (tile z) = 1 := fun x ω => by
    rw [← measure_iUnion disjoint_tile measurableSet_tile, iUnion_tile, hK]
  have h5 : ∀ z, Measurable fun x : Plane => ∫⁻ ω, K ω x (tile z) ∂μ := fun z =>
    (hm z).lintegral_prod_left'
  rw [← lintegral_tsum fun z => (h5 z).aemeasurable]
  have h4 : ∀ x : Plane, ∑' z, ∫⁻ ω, K ω x (tile z) ∂μ = 1 := fun x => by
    rw [← lintegral_tsum fun z => (hx z x).aemeasurable]
    simp only [hs, lintegral_const, measure_univ, mul_one]
  simp only [h4, setLIntegral_const, one_mul, BgMean.volume_unitCell]

/-- The integral of the density over the cell, by duality, in terms of the shifted drifts. -/
private lemma density_cell (hG : Gauge.Duality.Stmt) (hA : Resolvent.Affine.Stmt) {η r : ℝ}
    (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) :
    ∫⁻ x in unitCell, ENNReal.ofReal (density η b r x) = ∑' z : Fin 2 → ℤ, ∫⁻ x in unitCell,
      resolventLaw η (Drift.shift (latticePoint (-z)) b) r x (tile (-z)) := by
  have h := (hG η r b hη hr b.measurable_coe b.norm_value_le).1 (unitCell.indicator 1)
    (measurable_one.indicator BgMean.measurableSet_unitCell)
  simp only [lintegral_indicator_one BgMean.measurableSet_unitCell] at h
  rw [← lintegral_indicator BgMean.measurableSet_unitCell]
  have e : ∀ y, unitCell.indicator (fun x => ENNReal.ofReal (density η b r x)) y =
      ENNReal.ofReal (density η b r y) * unitCell.indicator 1 y := fun y => by
    by_cases hy : y ∈ unitCell <;> simp [hy]
  simp only [e]
  rw [← h, lintegral_tiles]
  refine tsum_congr fun z => lintegral_congr fun x => ?_
  have e1 : x - latticePoint z = latticePoint (-z) + x := by
    ext i; simp [latticePoint]; ring
  rw [e1, law_shift hA hr b _ _ BgMean.measurableSet_unitCell, tile]

end GaugeNorms

open GaugeNorms in
/-- `u.DENS.mean`: the expectation of the density has average one over the unit cell. -/
theorem Gauge.DensityMean.proof_of (hG : Gauge.Duality.Stmt) (hA : Resolvent.Affine.Stmt)
    (hL : Resolvent.Law.Stmt) (hM : Model.Measurable.Stmt.{0}) : Gauge.DensityMean.Stmt := by
  intro μ _ Q η r hμ hη hr
  obtain ⟨_, _, _, hP⟩ := hL (η * r)
  simp only [density_cell hG hA hη hr]
  exact sum_tiles μ (T := fun z => Drift.shift (latticePoint z))
    (K := fun b : Drift => resolventLaw η b r)
    (fun z => (Drift.continuous_shift (latticePoint z)).measurable) hμ.stationary
    (fun b x => ((hP η r b hη hr le_rfl b.measurable_coe b.norm_value_le).2 x).1.measure_univ)
    (fun z => measurable_law hM Drift.measurable_value (fun b x => b.norm_value_le x) hr
      (measurableSet_tile z))

end PlanarDrift
