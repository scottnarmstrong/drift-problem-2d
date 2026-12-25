module

public import PlanarDrift.Proofs.Elliptic.NormsGrid.L2

/-! Rules for `fracSq` and `posNorm` which the targets of `Statements/Elliptic/NormsGrid.lean` need
(§6.1, §6.3): squares of the norms, functions which are equal almost everywhere, constants,
and finiteness. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.NormsGrid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {z : Plane} {l : ℝ}

lemma rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma fracSemi_sq (s : ℝ) (Ψ : Plane → E) : fracSemi s z l Ψ ^ 2 = fracSq s z l Ψ :=
  rpow_half_sq _

lemma posNorm_sq (s : ℝ) (Ψ : Plane → E) :
    posNorm s z l Ψ ^ 2 = avgNorm 2 z l Ψ ^ 2 + fracSq s z l Ψ :=
  rpow_half_sq _

omit [InnerProductSpace ℝ E] in
lemma memLp_of_avgNorm_ne_top (hl : 0 < l) {f : Plane → E} (h : avgNorm 2 z l f ≠ ∞) :
    MemLp f 2 (volume.restrict (openSquare z l)) :=
  (Norms.memLp_squareMeasure_iff hl).1 h.lt_top

lemma memLp_of_posNorm_ne_top (hl : 0 < l) {s : ℝ} {Ψ : Plane → E} (h : posNorm s z l Ψ ≠ ∞) :
    MemLp Ψ 2 (volume.restrict (openSquare z l)) :=
  memLp_of_avgNorm_ne_top hl (ne_top_of_le_ne_top h (Norms.avgNorm_le_posNorm s Ψ))

/-- A field with a finite seminorm is square integrable. -/
lemma memLp_of_fracSq_ne_top (hl : 0 < l) {s : ℝ} {g : Plane → E} (h : fracSq s z l g ≠ ∞) :
    MemLp g 2 (volume.restrict (openSquare z l)) := by
  have h0 : avgNorm 2 z l (fun x => g x - cellMean z l 0 g x) ^ 2 ≤ fracSq s z l g := by
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
    simp
  have h1 : avgNorm 2 z l (fun x => g x - cellMean z l 0 g x) ≠ ∞ := fun htop => by
    rw [htop] at h0
    exact h (top_le_iff.1 (le_trans (by simp) h0))
  have h2 := (memLp_of_avgNorm_ne_top hl h1).add
    (memLp_cellMean z l 0 g 2 (volume.restrict (openSquare z l)))
  have e : ((fun x => g x - cellMean z l 0 g x) + cellMean z l 0 g) = g := by
    funext x
    simp
  rwa [e] at h2

lemma fracSq_congr_ae (hl : 0 < l) (s : ℝ) {f g : Plane → E}
    (h : f =ᵐ[volume.restrict (openSquare z l)] g) : fracSq s z l f = fracSq s z l g := by
  refine tsum_congr fun i => ?_
  have hc : cellMean z l i f = cellMean z l i g := by
    funext x
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [average_congr (ae_mono (Measure.restrict_mono (cell_subset hl k) le_rfl) h)]
  have hsub : (fun x => f x - cellMean z l i f x)
      =ᵐ[squareMeasure z l] fun x => g x - cellMean z l i g x :=
    Measure.ae_smul_measure (h.mono fun x hx => by simp only [hx, hc]) _
  rw [avgNorm, avgNorm, eLpNorm_congr_ae hsub]

variable [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma cellMean_const [NormedSpace ℝ E] [CompleteSpace E] (hl : 0 < l) (i : ℕ) (c : E)
    {k : Idx i} {x : Plane} (hx : x ∈ cell z l i k) : cellMean z l i (fun _ => c) x = c := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := subCentre z l (3 ^ i) k) (side_pos hl i)
  rw [cellMean_of_mem hl _ hx, cell, Norms.setAverage_eq_integral, integral_const, probReal_univ,
    one_smul]

/-- The seminorm does not see constants. -/
lemma fracSq_sub_const (hl : 0 < l) (s : ℝ) (c : E) {g : Plane → E}
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    fracSq s z l (fun x => g x - c) = fracSq s z l g := by
  refine tsum_congr fun i => ?_
  have h : (fun x => g x - c - cellMean z l i (fun y => g y - c) x)
      =ᵐ[squareMeasure z l] fun x => g x - cellMean z l i g x := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_mem_iUnion_cells (z := z) hl i] with x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    rw [cellMean_sub hl i hg (memLp_const c), cellMean_const hl i c hk]
    abel
  rw [avgNorm, avgNorm, eLpNorm_congr_ae h]

end PlanarDrift.NormsGrid
