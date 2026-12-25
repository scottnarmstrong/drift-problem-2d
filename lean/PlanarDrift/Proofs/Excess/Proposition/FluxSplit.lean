module

public import PlanarDrift.Proofs.Bg.FracNorms.Divergence
public import PlanarDrift.Proofs.Excess.Contraction.Tools
public import PlanarDrift.Statements.Excess.Proposition
public import PlanarDrift.Statements.Excess.Transfer
public import PlanarDrift.Proofs.Closing.Excess1

/-! Target `Excess.FluxSplit`, the first display of Step 2 of the proof of Proposition 4.11, §12.6:
the
flux defect of a cell is the average of the corrected flux defects of its cells of generation `i`,
up to the residual and to the squares of the defects. Taken as a hypothesis: `Excess.LocalGauge`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace Proposition

/-- A field with the identities of the gauge in every square is of class `C¹`. -/
theorem contDiff_of_squares {e : Plane → Plane}
    (h : ∀ (z : Plane) (l : ℝ), 0 < l → ContDiffOn ℝ 1 e (openSquare z l)) : ContDiff ℝ 1 e :=
  contDiff_iff_contDiffAt.2 fun x => (h x 1 one_pos).contDiffAt
    ((Norms.isOpen_openSquare x 1).mem_nhds fun i => by simp)

/-- `|y - c| ≤ l` for a point of the square with centre `c` and side `l`. -/
theorem norm_sub_centre_le {c y : Plane} {l : ℝ} (hl : 0 < l) (hy : y ∈ openSquare c l) :
    ‖y - c‖ ≤ l := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left hl.le, Fin.sum_univ_two]
  have h : ∀ i, ‖(y - c) i‖ ^ 2 ≤ (l / 2) ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _) (hy i).le 2
  nlinarith [h 0, h 1, sq_nonneg l]

/-- The oscillation of a field in a smaller square, from its norm of order `α`. -/
theorem norm_sub_le_of_holderNorm {f : Plane → Plane} {α Y r l : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hl : 0 < l) (hY : 0 ≤ Y) {x c : Plane} (hsub : openSquare c l ⊆ openSquare x r)
    (h : holderNorm α x r f ≤ ENNReal.ofReal Y) {y : Plane} (hy : y ∈ openSquare c l) :
    ‖f y - f c‖ ≤ Y * (l / r) ^ α := by
  have hc : c ∈ openSquare c l := fun i => by simpa using hl
  rcases eq_or_ne y c with rfl | hyc
  · simp only [sub_self, norm_zero]; positivity
  have hd : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hyc)
  have h1 : ENNReal.ofReal (r ^ α) * (‖f y - f c‖ₑ / ‖y - c‖ₑ ^ α) ≤ ENNReal.ofReal Y := by
    refine le_trans (mul_le_mul' le_rfl ?_) (le_add_self.trans h)
    exact le_iSup₂_of_le y (hsub hy) (le_iSup₂ (f := fun (z : Plane) (_ : z ∈ openSquare x r) =>
      ‖f y - f z‖ₑ / ‖y - z‖ₑ ^ α) c (hsub hc))
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hd,
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff hY, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h1
  have h2 : ‖y - c‖ ^ α ≤ l ^ α :=
    Real.rpow_le_rpow hd.le (norm_sub_centre_le hl hy) hα.le
  rw [Real.div_rpow hl.le hr.le, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hY)

/-- The averages of `ρ_r - 1` and `k_r` over a square `U` of side `l` in the square of side `r`,
§12.6. -/
theorem abs_average_le {η r Y l : ℝ} {b : Drift} {x c : Plane} (hgauge : Excess.LocalGauge.Stmt)
    (hη : 0 < η) (hr : 0 < r) (hl : 0 < l) (hY : 0 ≤ Y) (hsub : openSquare c l ⊆ openSquare x r)
    (h : residualNorm η r x b ≤ ENNReal.ofReal Y) :
    |⨍ z in openSquare c l, (density η b r z - 1)| ≤ 4 * Y * (r / l) ^ (1 / 100 : ℝ) ∧
      |⨍ z in openSquare c l, stream η b r z| ≤ 4 * Y * (r / l) ^ (1 / 100 : ℝ) := by
  have hC1 : ContDiff ℝ 1 (residual η b r) :=
    contDiff_of_squares fun z l hl => (hgauge η r b hη hr z l hl).contDiffOn
  have hg := hgauge η r b hη hr c l hl
  have hm := (Norms.isOpen_openSquare c l).measurableSet
  set M := Y * (l / r) ^ (99 / 100 : ℝ) / r with hM
  have hosc : ∀ y ∈ frontier (openSquare c l), ‖residual η b r y - residual η b r c‖ ≤ M := by
    intro y hy
    have hcl : IsClosed {y | ‖residual η b r y - residual η b r c‖ ≤ M} :=
      isClosed_le (hC1.continuous.sub continuous_const).norm continuous_const
    refine closure_minimal (fun y hy => ?_) hcl (frontier_subset_closure hy)
    have := norm_sub_le_of_holderNorm (by norm_num) hr hl hY hsub h hy
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le] at this
    rw [mem_ofPred_eq, hM, le_div_iff₀ hr, mul_comm]
    exact this
  obtain ⟨h1, h2⟩ := Bg.DivergenceMean.proof _ c _ l M hC1 hl hosc
  have e : r ^ 2 * (4 * M / l) = 4 * Y * (r / l) ^ (1 / 100 : ℝ) := by
    have e1 : (r / l) ^ (1 / 100 : ℝ) = r / l * (l / r) ^ (99 / 100 : ℝ) := by
      rw [← inv_div r l, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_one_add' (by positivity) (by norm_num)]
      norm_num
    rw [e1, hM]
    field_simp
  have e2 : ⨍ z in openSquare c l, (density η b r z - 1) =
      r ^ 2 * ⨍ z in openSquare c l, divergence (residual η b r) z := by
    rw [← Contraction.average_mul]
    exact setAverage_congr_fun hm (.of_forall fun z hz => (hg.divergence_eq z hz).symm)
  have e3 : ⨍ z in openSquare c l, stream η b r z =
      r ^ 2 * ⨍ z in openSquare c l, curl (residual η b r) z := by
    rw [← Contraction.average_mul]
    exact setAverage_congr_fun hm (.of_forall fun z hz => (hg.curl_eq z hz).symm)
  rw [e2, e3, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r), ← e]
  exact ⟨mul_le_mul_of_nonneg_left h1 (sq_nonneg r), mul_le_mul_of_nonneg_left h2 (sq_nonneg r)⟩

/-- A coefficient field is integrable in a square. -/
theorem integrableOn_coeff {ρ k : Plane → ℝ} {z : Plane} {l : ℝ}
    (hc : IsCoeff (openSquare z l) ρ k) :
    IntegrableOn (fun x => ρ x - 1) (openSquare z l) ∧ IntegrableOn k (openSquare z l) := by
  obtain ⟨M, hM, hb⟩ := hc.bounds
  have hfin := Spaces.isFiniteMeasure_openSquare z l
  constructor
  · refine Integrable.of_bound (hc.aestronglyMeasurable_rho.sub aestronglyMeasurable_const) (M + 1)
      (hb.mono fun x hx => ?_)
    have := inv_pos.2 hM
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2.1]
  · exact Integrable.of_bound hc.aestronglyMeasurable_k M (hb.mono fun x hx => hx.2.2)

end Proposition

open Proposition FluxDefect

/-- The first display of Step 2, §12.6. -/
theorem Excess.FluxSplit.proof_of (hgauge : Excess.LocalGauge.Stmt) : Excess.FluxSplit.Stmt := by
  refine ⟨12, by norm_num, fun η r σ E Y b x j i K hη hr1 hσ hE hY hYr hD => ?_⟩
  have hr : 0 < r := by linarith
  have hl : 0 < r / 3 ^ j := by positivity
  have hsub : cell x r j K ⊆ openSquare x r := cell_subset_square hr K
  have hco : IsCoeff (openSquare (subCentre x r (3 ^ j) K) (r / 3 ^ j)) (density η b r)
      (stream η b r) := (hgauge η r b hη hr _ _ hl).isCoeff
  obtain ⟨ha, hk⟩ := abs_average_le hgauge hη hr hl hY hsub hYr
  have e3 : (r / (r / 3 ^ j)) ^ (1 / 100 : ℝ) = (3 : ℝ) ^ ((j : ℝ) / 100) := by
    rw [div_div_cancel₀ hr.ne', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div]
  rw [e3] at ha hk
  have hsum := Excess.FluxDefectSum.proof _ _ hl _ _ σ hco hσ i (fun _ => E) fun K' => ⟨hE, hD K'⟩
  obtain ⟨hi1, hi2⟩ := integrableOn_coeff hco
  have ea := Contraction.average_cells Bg.Cells.proof hl i hi1
  have ek := Contraction.average_cells Bg.Cells.proof hl i hi2
  have hcard : (9 ^ i : ℝ)⁻¹ * ∑ _K : Fin 2 → Fin (3 ^ i), E ^ 2 = E ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, mul_comm i, pow_mul, nsmul_eq_mul, ← mul_assoc]
    push_cast
    norm_num
  rw [hcard] at hsum
  set a := ⨍ z in openSquare (subCentre x r (3 ^ j) K) (r / 3 ^ j), (density η b r z - 1)
  set κ := ⨍ z in openSquare (subCentre x r (3 ^ j) K) (r / 3 ^ j), stream η b r z
  set S := Y * (3 : ℝ) ^ ((j : ℝ) / 100) with hS
  intro p
  have e : matVec (fluxDefect (cell x r j K) (density η b r) (stream η b r) σ -
        (9 ^ i : ℝ)⁻¹ • ∑ K', correctedFluxDefect
          (cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K') (density η b r) (stream η b r) σ) p =
      matVec (fluxDefect (cell x r j K) (density η b r) (stream η b r) σ -
        (9 ^ i : ℝ)⁻¹ • ∑ K', fluxDefect
          (cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K') (density η b r) (stream η b r) σ) p +
        ((σ * a) • p - κ • rot p) := by
    have e4 : (9 ^ i : ℝ)⁻¹ • ∑ K', correctedFluxDefect
          (cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K') (density η b r) (stream η b r) σ =
        (9 ^ i : ℝ)⁻¹ • ∑ K', fluxDefect
          (cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K') (density η b r) (stream η b r) σ -
          (σ * a) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + κ • rotMatrix := by
      simp only [correctedFluxDefect, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_smul, ← Finset.mul_sum, smul_add, smul_sub, smul_smul]
      rw [ea, ek]
      simp only [smul_eq_mul]
      congr 3
      ring
    rw [e4, ← FluxDefect.matVec_rotMatrix]
    simp only [matVec_sub, matVec_add, matVec_smul, matVec_one]
    abel
  rw [e]
  have h1 : ‖(σ * a) • p‖ ≤ 8 * S * ‖p‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hσ.1] : 0 ≤ σ)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := mul_le_mul hσ.2 ha (abs_nonneg _) (by norm_num)
    linarith
  have h2 : ‖κ • rot p‖ ≤ 4 * S * ‖p‖ := by
    rw [norm_smul, Real.norm_eq_abs, Spaces.norm_rot]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add (hsum p) (norm_sub_le _ _)).trans ?_)
  have h3 := mul_nonneg (sq_nonneg E) (norm_nonneg p)
  linarith

end PlanarDrift
