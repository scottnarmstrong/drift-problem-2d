module

public import PlanarDrift.Proofs.Bg.FracNorms.DivergenceNorm
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import PlanarDrift.Proofs.Bg.Basic.Square

/-! For `Bg.InteriorHalf` (§8.2): in the unit square the distance in `L²` of a field from its
averages over the cells of generation `i` is bounded by its increments over the vectors of length at
most `2 · 3^{-i}`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.FracNorms

lemma avgNorm_one_sq {f : Plane → Plane}
    (hf : AEStronglyMeasurable f (volume.restrict (openSquare 0 1))) :
    avgNorm 2 0 1 f ^ 2 = ∫⁻ x in openSquare 0 1, ‖f x‖ₑ ^ 2 := by
  rw [avgNorm, Norms.squareMeasure_one]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  norm_num at h
  exact h

/-- Jensen's inequality for the distance from the average over a square. -/
lemma enorm_sub_average_sq_le {q : Plane → Plane} (hq : MemLp q 2 volume) {c : Plane} {t : ℝ}
    (ht : 0 < t) (x : Plane) : ‖q x - ⨍ y in openSquare c t, q y‖ₑ ^ 2 ≤
      (volume (openSquare c t))⁻¹ * ∫⁻ y in openSquare c t, ‖q x - q y‖ₑ ^ 2 := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := c) ht
  have hq' : MemLp q 2 (squareMeasure c t) :=
    (Norms.memLp_squareMeasure_iff ht).2 (hq.restrict _)
  have hd : MemLp (fun y => q x - q y) 2 (squareMeasure c t) := (memLp_const _).sub hq'
  have e : q x - ⨍ y in openSquare c t, q y = ∫ y, (q x - q y) ∂squareMeasure c t := by
    rw [Norms.setAverage_eq_integral, integral_sub (integrable_const _)
      (hq'.integrable one_le_two)]
    simp
  have h1 : ‖∫ y, (q x - q y) ∂squareMeasure c t‖ₑ ≤
      eLpNorm (fun y => q x - q y) 2 (squareMeasure c t) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hd.aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hd.aestronglyMeasurable
  norm_num at h2
  rw [e]
  refine (pow_le_pow_left' h1 2).trans ?_
  rw [h2, squareMeasure, lintegral_smul_measure, smul_eq_mul]

/-- The rate `3^{-i/2}` from the increments. -/
lemma avgNorm_sub_cellMean_sq_le (hC : Bg.Cells.Stmt) {q : Plane → Plane} (hq : MemLp q 2 volume)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ h : Plane,
      ∫⁻ x in openSquare 0 1, ‖q x - q (x - h)‖ₑ ^ 2 ≤ ENNReal.ofReal (‖h‖ * A)) (i : ℕ) :
    avgNorm 2 0 1 (fun x => q x - cellMean 0 1 i q x) ^ 2 ≤
      ENNReal.ofReal (8 * ((3 : ℝ) ^ i)⁻¹ * A) := by
  set t : ℝ := 1 / 3 ^ i with ht
  have ht0 : 0 < t := by positivity
  set B := openSquare (0 : Plane) (2 * t) with hB
  have hBm : MeasurableSet B := (Norms.isOpen_openSquare _ _).measurableSet
  have hvol : ∀ (c : Plane) {a : ℝ}, 0 < a → volume (openSquare c a) = ENNReal.ofReal (a ^ 2) :=
    fun c a ha => by
      rw [← volume_real_square ha (z := c), ofReal_measureReal
          (Spaces.volume_openSquare_ne_top _ _)]
  have hqm := hq.aestronglyMeasurable
  have hcm : AEStronglyMeasurable (cellMean 0 1 i q) (volume.restrict (openSquare 0 1)) := by
    refine (Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_).aestronglyMeasurable
    exact stronglyMeasurable_const.indicator (measurableSet_cell i k)
  have hjoint : AEMeasurable (fun p : Plane × Plane => ‖q p.1 - q (p.1 - p.2)‖ₑ ^ 2)
      ((volume.restrict (openSquare 0 1)).prod (volume.restrict B)) := by
    have h1 : AEStronglyMeasurable (fun p : Plane × Plane => q p.1 - q (p.1 - p.2))
        ((volume : Measure Plane).prod volume) :=
      hqm.comp_fst.sub (hqm.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume))
    rw [Measure.prod_restrict]
    exact (h1.enorm.pow_const 2).restrict
  rw [avgNorm_one_sq (f := fun x => q x - cellMean 0 1 i q x) (hqm.restrict.sub hcm)]
  have hd : Pairwise fun k k' => Disjoint (cell 0 1 i k) (cell 0 1 i k') := by
    have h := ((hC 0 1 one_pos).1 (3 ^ i) (by positivity)).1
    push_cast at h
    exact h
  have hnull : volume (openSquare 0 1 \ ⋃ k, cell 0 1 i k) = 0 := by
    have h := ((hC 0 1 one_pos).1 (3 ^ i) (by positivity)).2.2
    push_cast at h
    exact h
  have hcell : ∀ k, ∫⁻ x in cell 0 1 i k, ‖q x - cellMean 0 1 i q x‖ₑ ^ 2 ≤
      (ENNReal.ofReal (t ^ 2))⁻¹ * ∫⁻ x in cell 0 1 i k, ∫⁻ h in B, ‖q x - q (x - h)‖ₑ ^ 2 := by
    intro k
    rw [← lintegral_const_mul' _ _ (by rw [ENNReal.inv_ne_top]; simpa using ht0.ne')]
    refine setLIntegral_mono' (measurableSet_cell i k) fun x hx => ?_
    rw [cellMean_of_mem hC one_pos hx]
    refine (enorm_sub_average_sq_le hq ht0 x).trans ?_
    rw [hvol _ ht0]
    refine mul_le_mul' le_rfl ?_
    have hm : MeasurableSet (openSquare (subCentre 0 1 (3 ^ i) k) t) := measurableSet_cell i k
    rw [← lintegral_indicator hm, ← lintegral_indicator hBm, ← lintegral_sub_left_eq_self _ x]
    refine lintegral_mono fun y => ?_
    by_cases hy : x - y ∈ openSquare (subCentre 0 1 (3 ^ i) k) t
    · have hyB : y ∈ B := fun j => by
        have a := hy j
        have b := hx j
        simp only [PiLp.sub_apply, PiLp.zero_apply, sub_zero, abs_lt] at a b ⊢
        constructor <;> linarith [a.1, a.2, b.1, b.2]
      rw [indicator_of_mem hy, indicator_of_mem hyB]
    · rw [indicator_of_notMem hy]; exact zero_le
  calc ∫⁻ x in openSquare 0 1, ‖q x - cellMean 0 1 i q x‖ₑ ^ 2
      ≤ ∫⁻ x in ⋃ k, cell 0 1 i k, ‖q x - cellMean 0 1 i q x‖ₑ ^ 2 :=
        lintegral_mono' (Measure.restrict_mono_ae (ae_le_set.2 hnull)) le_rfl
    _ = ∑ k, ∫⁻ x in cell 0 1 i k, ‖q x - cellMean 0 1 i q x‖ₑ ^ 2 := by
        rw [lintegral_iUnion (measurableSet_cell i) hd, tsum_fintype]
    _ ≤ ∑ k, (ENNReal.ofReal (t ^ 2))⁻¹ *
          ∫⁻ x in cell 0 1 i k, ∫⁻ h in B, ‖q x - q (x - h)‖ₑ ^ 2 :=
        Finset.sum_le_sum fun k _ => hcell k
    _ = (ENNReal.ofReal (t ^ 2))⁻¹ *
          ∫⁻ x in ⋃ k, cell 0 1 i k, ∫⁻ h in B, ‖q x - q (x - h)‖ₑ ^ 2 := by
        rw [lintegral_iUnion (measurableSet_cell i) hd, tsum_fintype, Finset.mul_sum]
    _ ≤ (ENNReal.ofReal (t ^ 2))⁻¹ *
          ∫⁻ x in openSquare 0 1, ∫⁻ h in B, ‖q x - q (x - h)‖ₑ ^ 2 := by
        gcongr
        exact iUnion_subset fun k => cell_subset hC one_pos i k
    _ = (ENNReal.ofReal (t ^ 2))⁻¹ *
          ∫⁻ h in B, ∫⁻ x in openSquare 0 1, ‖q x - q (x - h)‖ₑ ^ 2 := by
        rw [lintegral_lintegral_swap hjoint]
    _ ≤ (ENNReal.ofReal (t ^ 2))⁻¹ * ∫⁻ _ in B, ENNReal.ofReal (2 * t * A) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' hBm fun y hy => (h y).trans ?_)
        have := Basic.norm_sub_le_of_mem hy
        rw [sub_zero] at this
        gcongr
    _ = _ := by
        rw [setLIntegral_const, hB, hvol _ (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [ht]
        field_simp
        ring

end PlanarDrift.FracNorms
