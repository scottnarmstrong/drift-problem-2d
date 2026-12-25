module

public import PlanarDrift.Statements.Bg.ProbSums
import PlanarDrift.Proofs.Bg.Sums.Classes
import Mathlib.Probability.Moments.SubGaussian

/-! Target `Bg.ColoredHoeffding.Stmt`: Hoeffding's inequality with classes, node `b.hoeffding`,
used at §5.1 and §12.6 of the paper. One class is Mathlib's inequality for sub-Gaussian
variables; the classes and Fatou's lemma are in `Classes.lean`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarDrift

/-- The tail of the sum of the members of one class in a finite set. -/
private theorem hoeffding_class {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ι → Ω → ℝ) (B : ι → ℝ) (s : Finset ι)
    (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    (hB : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B i) {V : ℝ} (hV : ∑ i ∈ s, B i ^ 2 ≤ V)
    {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t < |∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂P)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * V))) := by
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun i _ => sq_nonneg (B i)).trans hV
  have hsub : ∀ i ∈ s, HasSubgaussianMGF (fun ω => X i ω - ∫ ω', X i ω' ∂P)
      ((‖B i - -B i‖₊ / 2) ^ 2) P := fun i _ =>
    hasSubgaussianMGF_of_mem_Icc (hX i) ((hB i).mono fun ω h => abs_le.1 h)
  have hind' : iIndepFun (fun i ω => X i ω - ∫ ω', X i ω' ∂P) P :=
    hind.comp (fun i x => x - ∫ ω', X i ω' ∂P) fun i => measurable_id.sub_const _
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind' hsub
  have hc : ((∑ i ∈ s, (‖B i - -B i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) ≤ V := by
    refine le_trans (le_of_eq ?_) hV
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    ring
  have hV' : HasSubgaussianMGF (fun ω => ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂P)) ⟨V, hV0⟩ P :=
    ⟨hsum.integrable_exp_mul, fun r => (hsum.mgf_le r).trans <| Real.exp_le_exp.2 <| by
      have := mul_le_mul_of_nonneg_right hc (sq_nonneg r)
      change _ ≤ V * r ^ 2 / 2
      linarith⟩
  exact BgSums.measure_abs_gt_le_two _ (hV'.measure_ge_le ht) (hV'.neg.measure_ge_le ht)

/-- `b.hoeffding`, §5.1 and §12.6. -/
theorem Bg.ColoredHoeffding.proof : Bg.ColoredHoeffding.Stmt := by
  intro Ω ι κ _ _ _ _ P _ color X S B V hX hind hB hV hS u hu
  classical
  refine BgSums.measure_abs_gt_le_of_hasSum hS fun s => ?_
  have hn : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  refine (BgSums.measure_abs_sum_le_of_classes color s
    (fun i ω => X i ω - ∫ ω', X i ω' ∂P)
    (R := 2 * Real.exp (-(u ^ 2 / (2 * Fintype.card κ ^ 2 * V)))) fun c => ?_).trans_eq
    (by congr 1; ring)
  have hVc : ∑ i ∈ s.subtype (fun i => color i = c), B i ^ 2 ≤ V := by
    rw [Finset.sum_subtype_eq_sum_filter (fun i => B i ^ 2)]
    exact hV _
  have h := hoeffding_class (P := P) (fun i : {i // color i = c} => X i)
    (fun i => B i) (s.subtype fun i => color i = c) (fun i => hX i) (hind c) (fun i => hB i)
    hVc (div_nonneg hu hn)
  have he : -((u / Fintype.card κ) ^ 2) / (2 * V) =
      -(u ^ 2 / (2 * Fintype.card κ ^ 2 * V)) := by
    rw [neg_div, div_pow, div_div]
    ring
  rwa [he] at h

end PlanarDrift

end
