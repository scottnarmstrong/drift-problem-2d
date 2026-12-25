module

public import PlanarDrift.Statements.Bg.Layer
import PlanarDrift.Proofs.Bg.Lipschitz.Charts

/-! The norm `layerNorm` of `L²` with the weight `dist^{-5/4}` bounds the norm of `L²` in the
layer at the boundary (§13.3). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- In the layer of width `t` the norm of `L²` is at most `t^{5/8}` times `layerNorm`. -/
theorem eLpNorm_layer_le {U : Set Plane} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {t : ℝ}
    (ht : 0 < t) {w : Plane → ℝ} (hw : AEStronglyMeasurable w (volume.restrict U)) :
    eLpNorm w 2 (volume.restrict {x ∈ U | Metric.infDist x Uᶜ < t}) ≤
      ENNReal.ofReal (t ^ (5 / 8 : ℝ)) * layerNorm U w := by
  have hs : {x ∈ U | Metric.infDist x Uᶜ < t} ⊆ U := sep_subset _ _
  have hm : MeasurableSet {x ∈ U | Metric.infDist x Uᶜ < t} :=
    (Lip.isOpen_layer hUo t).measurableSet
  have e : ENNReal.ofReal (t ^ (5 / 8 : ℝ)) = ENNReal.ofReal (t ^ (5 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul ht.le]
    norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero (by simp)
    (hw.mono_measure (Measure.restrict_mono hs le_rfl)), layerNorm, e,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (setLIntegral_mono' hm fun x hx => ?_) (lintegral_mono_set hs)
  have h0 : 0 < Metric.infDist x Uᶜ :=
    (hUo.isClosed_compl.notMem_iff_infDist_pos (Lip.compl_nonempty hUb)).1 fun hc => hc hx.1
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  refine le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 ?_)
  have h1 := Real.rpow_le_rpow_of_nonpos h0 hx.2.le (show (-(5 / 4) : ℝ) ≤ 0 by norm_num)
  calc (1 : ℝ) = t ^ (5 / 4 : ℝ) * t ^ (-(5 / 4) : ℝ) := by
        rw [← Real.rpow_add ht]; norm_num
    _ ≤ _ := by gcongr

end PlanarDrift
