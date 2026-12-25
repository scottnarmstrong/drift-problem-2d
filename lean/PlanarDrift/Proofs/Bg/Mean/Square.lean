module

public import PlanarDrift.Statements.Bg.ProbMean
public import PlanarDrift.Proofs.Bg.Mean.Cells
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Target `Bg.SquareMean.Stmt` of node `b.stationary.mean`, §12.4: the average of a periodic
function over a square of side `r ≥ 1` is its average over a cell, up to `16 / r` times the average
of its absolute value. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- The integral of the absolute value of a periodic function over a square of side `r ≥ 1`. -/
theorem BgMean.setIntegral_openSquare_norm_le {m : Plane → ℝ} (hm : LocallyIntegrable m volume)
    (hper : ∀ k : Fin 2 → ℤ, ∀ᵐ x, m (x + latticePoint k) = m x) (z : Plane) {r : ℝ}
    (hr : 1 ≤ r) :
    ∫ x in openSquare z r, |m x| ≤ (r + 2) ^ 2 * ∫ x in unitCell, |m x| := by
  have hm' : LocallyIntegrable (fun x => |m x|) volume := BgMean.locallyIntegrable_norm hm
  have hper' : ∀ k : Fin 2 → ℤ, ∀ᵐ x, |m (x + latticePoint k)| = |m x| :=
    fun k => (hper k).mono fun x hx => by rw [hx]
  calc ∫ x in openSquare z r, |m x|
      ≤ ∫ x in ⋃ k ∈ BgMean.outerCells z r, BgMean.cellAt k, |m x| :=
        setIntegral_mono_set (BgMean.integrableOn_biUnion_cellAt hm' _)
          (ae_of_all _ fun x => abs_nonneg _)
          (BgMean.openSquare_subset_biUnion_outerCells z r).eventuallyLE
    _ = (BgMean.outerCells z r).card * ∫ x in unitCell, |m x| :=
        BgMean.setIntegral_biUnion_cellAt hm' hper' _
    _ ≤ (r + 2) ^ 2 * ∫ x in unitCell, |m x| :=
        mul_le_mul_of_nonneg_right (BgMean.card_cells z hr).2.2.2
          (integral_nonneg fun x => abs_nonneg _)

theorem Bg.SquareMean.proof : Bg.SquareMean.Stmt := by
  refine ⟨16, fun r z m hr hm hper => ?_⟩
  have hr0 : 0 < r := by linarith
  set I := BgMean.innerCells z r with hI
  set O := BgMean.outerCells z r with hO
  set UI := ⋃ k ∈ I, BgMean.cellAt k with hUI
  set UO := ⋃ k ∈ O, BgMean.cellAt k with hUO
  set Q := openSquare z r with hQ
  set M := ∫ x in unitCell, m x with hM
  set A := ∫ x in unitCell, |m x| with hA
  have hm' : LocallyIntegrable (fun x => |m x|) volume := BgMean.locallyIntegrable_norm hm
  have hper' : ∀ k : Fin 2 → ℤ, ∀ᵐ x, |m (x + latticePoint k)| = |m x| :=
    fun k => (hper k).mono fun x hx => by rw [hx]
  have hsub1 : UI ⊆ Q := BgMean.biUnion_innerCells_subset z r
  have hsub2 : Q ⊆ UO := BgMean.openSquare_subset_biUnion_outerCells z r
  have hUImeas : MeasurableSet UI :=
    I.measurableSet_biUnion fun k _ => BgMean.measurableSet_cellAt k
  have hQint : IntegrableOn m Q :=
    (BgMean.integrableOn_biUnion_cellAt hm O).mono_set hsub2
  have hsplit : (∫ x in UI, m x) + ∫ x in Q \ UI, m x = ∫ x in Q, m x := by
    have := integral_inter_add_sdiff (s := Q) hUImeas hQint
    rwa [inter_eq_right.2 hsub1] at this
  have hIM : ∫ x in UI, m x = I.card * M := BgMean.setIntegral_biUnion_cellAt hm hper I
  set E := ∫ x in Q \ UI, m x with hE
  have hEle : |E| ≤ ((O.card : ℝ) - I.card) * A := by
    have hUOint : IntegrableOn (fun x => |m x|) UO :=
      BgMean.integrableOn_biUnion_cellAt hm' O
    have h1 : |E| ≤ ∫ x in Q \ UI, |m x| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Q \ UI)) m
    have h2 : ∫ x in Q \ UI, |m x| ≤ ∫ x in UO \ UI, |m x| :=
      setIntegral_mono_set (hUOint.mono_set sdiff_subset) (ae_of_all _ fun x => abs_nonneg _)
        (sdiff_subset_sdiff_left hsub2).eventuallyLE
    have h3 : (∫ x in UI, |m x|) + ∫ x in UO \ UI, |m x| = ∫ x in UO, |m x| := by
      have := integral_inter_add_sdiff (s := UO) hUImeas hUOint
      rwa [inter_eq_right.2 (hsub1.trans hsub2)] at this
    have h4 : ∫ x in UI, |m x| = I.card * A := BgMean.setIntegral_biUnion_cellAt hm' hper' I
    have h5 : ∫ x in UO, |m x| = O.card * A := BgMean.setIntegral_biUnion_cellAt hm' hper' O
    nlinarith
  have hA0 : 0 ≤ A := integral_nonneg fun x => abs_nonneg _
  have hMA : |M| ≤ A := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := volume.restrict unitCell) m
  obtain ⟨c1, c2, c3, -⟩ := BgMean.card_cells z hr
  have havg : (⨍ x in Q, m x) - M = (((I.card : ℝ) - r ^ 2) * M + E) / r ^ 2 := by
    rw [setAverage_eq, Hoelder.volume_real_openSquare z hr0.le, ← hsplit, hIM, smul_eq_mul]
    field_simp
    ring
  have hIr : |(I.card : ℝ) - r ^ 2| ≤ 8 * r := by
    rw [abs_le]
    constructor <;> linarith
  have hnum : |((I.card : ℝ) - r ^ 2) * M + E| ≤ 16 * r * A := by
    calc |((I.card : ℝ) - r ^ 2) * M + E|
        ≤ |(I.card : ℝ) - r ^ 2| * |M| + |E| := by
          rw [← abs_mul]
          exact abs_add_le _ _
      _ ≤ 8 * r * A + 8 * r * A :=
          add_le_add (mul_le_mul hIr hMA (abs_nonneg _) (by positivity))
            (hEle.trans (mul_le_mul_of_nonneg_right c3 hA0))
      _ = 16 * r * A := by ring
  rw [havg, abs_div, abs_of_pos (pow_pos hr0 2), div_le_iff₀ (pow_pos hr0 2)]
  calc _ ≤ 16 * r * A := hnum
    _ = 16 / r * A * r ^ 2 := by
        field_simp

end PlanarDrift
