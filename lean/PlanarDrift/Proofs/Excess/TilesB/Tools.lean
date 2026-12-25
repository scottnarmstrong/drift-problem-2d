module

public import PlanarDrift.Proofs.Bg.FracNorms.Divergence
public import PlanarDrift.Proofs.Excess.AssemblyFluxes
public import PlanarDrift.Proofs.Closing.Excess1

/-! Tools for Lemma 12.5, Step 3 (§§12.5–12.6), and for the local flux defects (§12.5, §12.6):
the Hölder norm from bounds at the points, the averages of `ρ - 1` and `k` in a square from the
residual (3.5), and the corrected flux defect of a square from its defect. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace TilesB

variable {z : Plane} {l : ℝ}

/-- From bounds at the points to the normalized Hölder norm. -/
theorem holderNorm_le_of_points {E : Type*} [NormedAddCommGroup E] {α A B : ℝ} (hα : 0 < α)
    (hl : 0 < l) (hB : 0 ≤ B) {f : Plane → E} (h1 : ∀ x ∈ openSquare z l, ‖f x‖ ≤ A)
    (h2 : ∀ x ∈ openSquare z l, ∀ y ∈ openSquare z l, ‖f x - f y‖ ≤ B * (‖x - y‖ / l) ^ α) :
    holderNorm α z l f ≤ ENNReal.ofReal (A + B) := by
  have hz : z ∈ openSquare z l := fun i => by simpa using hl
  have hA : 0 ≤ A := (norm_nonneg _).trans (h1 z hz)
  have hla : 0 < l ^ α := Real.rpow_pos_of_pos hl _
  have e : B = l ^ α * (B / l ^ α) := by field_simp
  rw [ENNReal.ofReal_add hA hB, e, ENNReal.ofReal_mul hla.le]
  unfold holderNorm
  gcongr
  · exact iSup₂_le fun x hx => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h1 x hx)
  · refine iSup₂_le fun x hx => iSup₂_le fun y hy => ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((h2 x hx y hy).trans (le_of_eq ?_))
    rw [Real.div_rpow (norm_nonneg _) hl.le]
    ring

/-- The averages of `ρ_s - 1` and `k_s` over a square of side `s` are integrals of the residual
over the boundary, (3.5). -/
theorem gauge_average_le (hgauge : Excess.LocalGauge.Stmt) {η s M : ℝ} (hη : 0 < η) (hs : 0 < s)
    (b : Drift) (y : Plane) (hM : ∀ x ∈ openSquare y (3 * s), s * ‖residual η b s x‖ ≤ M) :
    |⨍ z in openSquare y s, (density η b s z - 1)| + |⨍ z in openSquare y s, stream η b s z| ≤
      8 * M := by
  have hc : ContDiff ℝ 1 (residual η b s) := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    exact (hgauge η s b hη hs x 1 one_pos).contDiffOn.contDiffAt
      ((Norms.isOpen_openSquare x 1).mem_nhds fun i => by simp)
  have hG := hgauge η s b hη hs y s hs
  have hfr : ∀ x ∈ frontier (openSquare y s), ‖residual η b s x - 0‖ ≤ M / s := by
    intro x hx
    rw [sub_zero, le_div_iff₀ hs, mul_comm]
    refine hM x fun i => ?_
    have hcl : IsClosed {x : Plane | |x i - y i| ≤ s / 2} :=
      isClosed_le (((PiLp.continuous_apply 2 _ i).sub continuous_const).abs) continuous_const
    have : |x i - y i| ≤ s / 2 :=
      closure_minimal (fun w hw => (hw i).le) hcl (frontier_subset_closure hx)
    linarith
  obtain ⟨h1, h2⟩ := Bg.DivergenceMean.proof (residual η b s) y 0 s (M / s) hc hs hfr
  have hm := (Norms.isOpen_openSquare y s).measurableSet
  have e1 : ⨍ z in openSquare y s, (density η b s z - 1) =
      s ^ 2 * ⨍ z in openSquare y s, divergence (residual η b s) z := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, mul_left_comm,
      ← integral_const_mul (s ^ 2)]
    exact congrArg _ (setIntegral_congr_fun hm fun x hx => (hG.divergence_eq x hx).symm)
  have e2 : ⨍ z in openSquare y s, stream η b s z =
      s ^ 2 * ⨍ z in openSquare y s, curl (residual η b s) z := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, mul_left_comm,
      ← integral_const_mul (s ^ 2)]
    exact congrArg _ (setIntegral_congr_fun hm fun x hx => (hG.curl_eq x hx).symm)
  have e3 : s ^ 2 * (4 * (M / s) / s) = 4 * M := by field_simp
  rw [e1, e2, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
  linarith

/-- The entries of the corrected flux defect, from the defect and the two averages. -/
theorem abs_corrected_le {ρ k : Plane → ℝ} {σ E B : ℝ} (hl : 0 < l)
    (hc : IsCoeff (openSquare z l) ρ k) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hE : 0 ≤ E) (hE1 : E ≤ 1)
    (hd : defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal E)
    (hB : |⨍ x in openSquare z l, (ρ x - 1)| + |⨍ x in openSquare z l, k x| ≤ B) (i j : Fin 2) :
    |correctedFluxDefect (openSquare z l) ρ k σ i j| ≤ 4 * E + 2 * B := by
  refine abs_correctedFluxDefect_le hσ
    ((Excess.FluxDefectPair.proof z l hl ρ k σ E hc hσ hE hd).1.mono ?_) hB i j
  nlinarith

end TilesB

end PlanarDrift
