module

public import PlanarDrift.Proofs.Excess.TilesB.Tools

/-! `Excess.LocalFluxBound` (§12.5, §12.6): on the event `𝒢(I)` the corrected flux defect of
`I` is at most `C ε`; this bound passes to `𝖥_I°`. -/

public section

open MeasureTheory Set
open scoped ENNReal
open PlanarDrift.DualAux (defect_le_excess)

namespace PlanarDrift

namespace TilesB

/-- The central square of the nine squares of the halo. -/
theorem subCentre_three (y : Plane) (s : ℝ) :
    subCentre y ((3 : ℕ) * s) 3 (fun _ => 1) = y := by
  ext i; simp [subCentre]; ring

/-- The corrected flux defect of `I` on the event `𝒢(I)`. -/
theorem abs_corrected_le_of_good (hgauge : Excess.LocalGauge.Stmt) {μ : Measure Drift}
    {Q η P ε s : ℝ} {y : Plane} (hη : 0 < η) (hs : 0 < s)
    (hσ : runningDiffusivity μ η s ∈ Icc (1 / 2 : ℝ) 2) (hε : ε ∈ Ioc (0 : ℝ) 1) {d : Drift}
    (hd : IsGoodHalo μ Q η P 3 ε s y d) (i j : Fin 2) :
    |correctedFluxDefect (openSquare y s) (density η d s) (stream η d s)
      (runningDiffusivity μ η s) i j| ≤ 20 * ε := by
  have h1 := hd.excess fun _ => 1
  rw [subCentre_three] at h1
  have h2 : ∀ x ∈ openSquare y (3 * s), s * ‖residual η d s x‖ ≤ ε := by
    intro x hx
    have h3 : ENNReal.ofReal ((3 : ℕ) * s) * ‖residual η d s x‖ₑ ≤ ENNReal.ofReal ε := by
      refine le_trans ?_ hd.residual
      gcongr
      refine le_trans ?_ le_self_add
      exact le_iSup₂ (f := fun x (_ : x ∈ openSquare y ((3 : ℕ) * s)) => ‖residual η d s x‖ₑ) x
        (by simpa using hx)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff hε.1.le] at h3
    have := mul_nonneg hs.le (norm_nonneg (residual η d s x))
    push_cast at h3
    linarith
  have h4 := abs_corrected_le hs (hgauge η s d hη hs y s hs).isCoeff hσ hε.1.le hε.2
    ((defect_le_excess y s _ _ _).trans h1) (gauge_average_le hgauge hη hs d y h2) i j
  linarith

end TilesB

open TilesB

/-- **`Excess.LocalFluxBound`**. -/
theorem Excess.LocalFluxBound.proof_of (hgauge : Excess.LocalGauge.Stmt)
    (hloc : Residual.LocalMean.Stmt) (hgood : Residual.GoodMeasurable.Stmt) :
    Excess.LocalFluxBound.Stmt := by
  refine ⟨20, by norm_num, fun μ _ Q η P ε s y hη hs hσ hε b i j => ?_⟩
  have hs0 : 0 < s := by linarith
  have hε0 := hε.1
  rcases le_or_gt s 1 with h | h
  · simp only [localFluxDefect, h, ite_true, abs_zero]; positivity
  · have hl : localFluxDefect μ Q η P ε s y b i j = Drift.localMean μ (halo 3 s y)
        (goodHalo μ Q η P 3 ε s y) (fun d => correctedFluxDefect (openSquare y s) (density η d s)
          (stream η d s) (runningDiffusivity μ η s) i j) b := ite_eq_right (not_le.2 h)
    rw [hl]
    exact (hloc ℝ μ (halo 3 s y) (goodHalo μ Q η P 3 ε s y)
      (Norms.isOpen_openSquare _ _).measurableSet (hgood μ Q η P ε s 3 y hη hs0).1).2.2.1 _
        (20 * ε) (by positivity)
        (fun d hd => abs_corrected_le_of_good hgauge hη hs0 hσ hε hd i j) b

end PlanarDrift
