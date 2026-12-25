module

public import PlanarDrift.Defs.FlowChain
public import PlanarDrift.Proofs.Model.Covariance.Symmetry
import PlanarDrift.Proofs.Elliptic.NormsGrid.Cells

/-! The coordinates as data, and the operators which commute with a symmetry of the square
(§7.2), for `Flow.FourLong.Stmt`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.CouplingB

/-! ### The coordinates as data -/

theorem ae_square_of_squareMeasure {l : ℝ} {P : Plane → Prop} (h : ∀ᵐ x ∂squareMeasure 0 l, P x) :
    ∀ᵐ x, x ∈ openSquare 0 l → P x := by
  rw [← ae_restrict_iff' (NormsGrid.measurableSet_openSquare 0 l)]
  rw [squareMeasure, ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h
  exact h.resolve_left (ENNReal.inv_ne_zero.2 (LocalSpace.volume_square_ne_top 0 l))

theorem fn_coord (l : ℝ) (i : Fin 2) (c : ℝ) :
    (c • LocalSpace.coord l i).fn =ᵐ[volume] (openSquare 0 l).indicator fun x => c * x i := by
  have hf : ContDiff ℝ 1 fun x : Plane => x i := by fun_prop
  have hH := LocalSpace.isH1_of_contDiff hf 0 l
  have h1 : LocalSpace.toLp l (LocalSpace.coord l i) =ᵐ[squareMeasure 0 l] fun x => x i := by
    have e : LocalSpace.toLp l (LocalSpace.coord l i) =
        (LocalSpace.memLp_squareMeasure hH.memLp).toLp _ := LocalSpace.toLp_ofH1 hH
    rw [e]
    exact MemLp.coeFn_toLp _
  have h2 : LocalSpace.toLp l (c • LocalSpace.coord l i) =ᵐ[squareMeasure 0 l]
      fun x => c * x i := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (LocalSpace.toLp l (LocalSpace.coord l i)), h1] with x h3 h4
    rw [h3, Pi.smul_apply, h4, smul_eq_mul]
  filter_upwards [ae_square_of_squareMeasure h2] with x hx
  unfold LocalSpace.fn
  by_cases h : x ∈ openSquare 0 l
  · rw [indicator_of_mem h, indicator_of_mem h, hx h]
  · rw [indicator_of_notMem h, indicator_of_notMem h]

/-! ### Symmetries -/

theorem integral_of_commutes {ℓ : ℝ} {O : Plane ≃ₗᵢ[ℝ] Plane}
    {T T' : LocalSpace ℓ →L[ℝ] SourceSpace} (h : CommutesWith O T T') {w w' : LocalSpace ℓ}
    (hw : w'.fn =ᵐ[volume] w.fn ∘ O) : (T' w').integral = (T w).integral := by
  rw [SourceSpace.integral, SourceSpace.integral, integral_congr_ae (h w w' hw)]
  exact O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding _

/-- The coordinates under a symmetry which maps the coordinate `j` to `c` times the coordinate `k`.
-/
theorem fn_coord_comp {l : ℝ} {O : Plane ≃ₗᵢ[ℝ] Plane} {j k : Fin 2} {c : ℝ}
    (hO : ∀ v, O v k = c * v j) (hc : c * c = 1)
    (hU : ∀ v, O v ∈ openSquare 0 l ↔ v ∈ openSquare 0 l) :
    (LocalSpace.coord l j).fn =ᵐ[volume] (c • LocalSpace.coord l k).fn ∘ O := by
  have h1 := fn_coord l j 1
  have h2 := O.measurePreserving.quasiMeasurePreserving.ae (fn_coord l k c)
  rw [one_smul] at h1
  filter_upwards [h1, h2] with x h3 h4
  rw [Function.comp_apply, h3, h4]
  by_cases h : x ∈ openSquare 0 l
  · rw [indicator_of_mem h, indicator_of_mem ((hU x).2 h), hO, ← mul_assoc, hc]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hU x).1 h'))]

theorem shift_conj (O : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) (b : Drift) :
    Drift.shift z (Drift.conj O b) = Drift.conj O (Drift.shift (O z) b) := by
  refine Drift.ext_ae ?_
  filter_upwards [Drift.shift_ae_eq (Drift.conj O b) z, Drift.conj_ae_eq (Drift.shift (O z) b) O,
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae (Drift.conj_ae_eq b O),
    O.measurePreserving.quasiMeasurePreserving.ae (Drift.shift_ae_eq b (O z))] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_add]

end PlanarDrift.CouplingB
