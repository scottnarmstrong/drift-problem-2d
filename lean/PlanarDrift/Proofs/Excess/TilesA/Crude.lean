module

public import PlanarDrift.Statements.Density.Main
public import PlanarDrift.Proofs.Closing.Excess1

/-! `Excess.TileCrudeProb`, Lemma 12.5 (i), §12.5, proof §12.5: Corollary 10.5 in `3□` for
moments of the order `2 n₀`, and Markov's inequality. -/

public section

open Filter Topology Set Real MeasureTheory
open scoped ENNReal

namespace PlanarDrift.TilesA

/-- A square in a square has the smaller side. -/
lemma side_le {y x : Plane} {a l : ℝ} (ha : 0 < a) (h : openSquare y a ⊆ openSquare x l) :
    a ≤ l := by
  by_contra! hc
  have hy : y ∈ openSquare x l := h fun i => by simpa using ha
  have h0 := abs_lt.1 (hy 0)
  -- a point which is too far to the right of the centre `x`, or to the left
  have key : ∀ t : ℝ, |t| < a / 2 → |y 0 + t - x 0| < l / 2 := fun t ht => by
    have h1 : y + EuclideanSpace.single 0 t ∈ openSquare y a := fun i => by
      fin_cases i
      · simpa using ht
      · simpa using ha
    simpa using h h1 0
  have k1 := abs_lt.1 (key (l / 2) (by rw [abs_of_pos (by linarith)]; linarith))
  have k2 := abs_lt.1 (key (-(l / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith))
  linarith [k1.2, k2.1]

end TilesA

open TilesA

theorem Excess.TileCrudeProb.proof_of (hD : Density.Squares.Stmt) :
    Excess.TileCrudeProb.Stmt := by
  intro μ _ Q hQ
  have hQ0 := hQ.nondegenerate
  obtain ⟨B, P₀, hB, hD⟩ := hD μ Q hQ 3200 (1 / 96) (by norm_num) (by norm_num)
  refine ⟨max P₀ (B + 4), le_max_of_le_right (by linarith), fun Cst P hCst hP => ?_⟩
  obtain ⟨hP0, hPB⟩ := max_le_iff.1 hP
  obtain ⟨η₁, hη₁, hD⟩ := hD Cst P hCst hP0
  set A : ℝ := (3 : ℝ) ^ (1 / 96 : ℝ) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨η₂, hη₂, hst⟩ := exists_eta_of_eventually
    (eventually_const_mul_rpow_le_rpow (A ^ (3200 : ℝ))
      (by linarith : P + 3 < 2 * P - B)) hQ0
  refine ⟨min 1 (min η₁ η₂), by positivity, ?_⟩
  rintro η ⟨hη0, hη⟩ R hR hS r hr x
  simp only [le_min_iff] at hη
  obtain ⟨hη1, k1, k2⟩ := hη
  have hR1 : 1 ≤ R := (one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1 (by norm_num)).trans hR
  have hr1 : 1 ≤ r := hR1.trans hr.1
  have hr0 : 0 < r := by linarith
  obtain ⟨Y, hYm, hY0, hYp, hY⟩ := hD η ⟨hη0, k1⟩ R hR1 hS r ⟨hr1, hr.2⟩ x (3 * r) (by positivity)
  have hg := coupling_pos hη0 hQ0 r
  have g1 := hst η ⟨hη0, k2⟩ r
  set g := coupling η Q r with hgd
  set T : ℝ := A⁻¹ * g ^ (-(P / 1600)) with hT
  have hT0 : 0 < T := by positivity
  have hsub : {b | ¬TileCrude g P η r x b} ⊆
      {b | ENNReal.ofReal (T ^ (3200 : ℝ)) ≤ ENNReal.ofReal (Y b ^ (3200 : ℝ))} := by
    intro b hb
    by_contra hc
    refine hb fun y h hh hyx => ?_
    have h3 : h ≤ 3 := le_of_mul_le_mul_right (side_le (by positivity) hyx) hr0
    have hYT : Y b ≤ T := by
      by_contra! hlt
      exact hc (ENNReal.ofReal_le_ofReal (rpow_le_rpow hT0.le hlt.le (by norm_num)))
    have e1 : h / 3 * (3 * r) = h * r := by ring
    obtain ⟨c1, c2⟩ := hY b (h / 3) ⟨by positivity, by linarith⟩ y (by rwa [e1])
    rw [e1] at c1 c2
    have e2 : (h / 3) ^ (-(1 / 96) : ℝ) * Y b ≤
        h ^ (-(1 / 96) : ℝ) * g ^ (-(P / tileOrder)) := by
      have e3 : (h / 3) ^ (-(1 / 96) : ℝ) = h ^ (-(1 / 96) : ℝ) * A := by
        rw [div_rpow hh.le (by norm_num), rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul]
      have e4 : ((tileOrder : ℕ) : ℝ) = 1600 := by norm_num [tileOrder]
      rw [e3, e4, mul_assoc]
      gcongr
      calc A * Y b ≤ A * T := by gcongr
        _ = _ := by rw [hT, mul_inv_cancel_left₀ hA0.ne']
    refine ⟨fun q q' => (c1 q q').trans (by gcongr), ?_⟩
    refine le_trans ?_ (c2.trans (ENNReal.ofReal_le_ofReal e2))
    have hm : AEStronglyMeasurable (density η b r) (squareMeasure y (h * r)) :=
      (Excess.LocalGauge.proof η r b hη0 hr0 y (h * r) (by positivity)).isCoeff
        |>.aestronglyMeasurable_rho.smul_measure _
    refine eLpNorm_mono_real hm fun z => ?_
    have hρ : 0 ≤ density η b r z := ENNReal.toReal_nonneg
    rw [norm_of_nonneg hρ]
    have := inv_nonneg.2 hρ
    have := abs_nonneg (stream η b r z)
    have := norm_nonneg (r • residual η b r z)
    linarith
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
    ((hYm.pow_const _).ennreal_ofReal).aemeasurable
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right hYp _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) g1)
  rw [hT, mul_rpow (by positivity) (by positivity), inv_rpow hA0.le, ← rpow_mul hg.le,
    ← div_div, div_inv_eq_mul, mul_comm (g ^ (-B)), mul_div_assoc, ← rpow_sub hg]
  congr 2
  ring

end PlanarDrift
