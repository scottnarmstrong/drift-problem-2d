module

public import PlanarDrift.Proofs.Excess.TilesA.Local
public import PlanarDrift.Proofs.Closing.Excess1

/-! `Excess.TileResidualProb`, §12.5: Proposition 4.10 with `T g^{1/2} = ε` and Proposition 11.11 in
the
nine squares of side `r` of `3□`. -/

public section

open Filter Topology Set Real MeasureTheory
open scoped ENNReal

namespace PlanarDrift

namespace TilesA

/-- The sum of the probabilities, with `T = g^{-1/1000}`. -/
private lemma eventually_prob (C c P : ℝ) (hC : 0 < C) (hc : 0 < c) (hP : 2 ≤ P) :
    ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ),
      9 * (C * exp (-(c * (g ^ (-(1 / 1000) : ℝ)) ^ 2)) + g ^ (3 * P) + g ^ (3 * P)) ≤
        g ^ (P + 3) := by
  filter_upwards [eventually_pos,
    eventually_log_pow_mul_rpow_le ((P + 4) / c) 1 (by norm_num : (0 : ℝ) < 1 / 500),
    eventually_const_mul_rpow_le_rpow (18 * C) (by linarith : P + 3 < P + 4),
    eventually_const_mul_rpow_le_rpow 36 (by linarith : P + 3 < 3 * P)] with g hg h1 h2 h3
  have e1 : (g ^ (-(1 / 1000) : ℝ)) ^ 2 = (g ^ (1 / 500 : ℝ))⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hg.le, ← rpow_neg hg.le]; norm_num
  have h4 : exp (-(c * (g ^ (-(1 / 1000) : ℝ)) ^ 2)) ≤ g ^ (P + 4) := by
    rw [e1, rpow_def_of_pos hg (P + 4)]
    refine exp_le_exp.2 ?_
    have hq : 0 < g ^ (1 / 500 : ℝ) := by positivity
    rw [pow_one, rpow_zero, log_inv, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hc] at h1
    have : (P + 4) * -log g ≤ c * (g ^ (1 / 500 : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hq]; exact h1
    linarith
  have h5 : C * exp (-(c * (g ^ (-(1 / 1000) : ℝ)) ^ 2)) ≤ C * g ^ (P + 4) := by gcongr
  linarith

end TilesA

open TilesA

theorem Excess.TileResidualProb.proof_of (hN : Residual.NextScale.Stmt)
    (hI : Residual.Increments.Stmt) :
    Excess.TileResidualProb.Stmt := by
  refine ⟨5000, by norm_num, fun μ _ Q hQ => ?_⟩
  have hQ0 := hQ.nondegenerate
  obtain ⟨C, c, P₁, hC, hc, hP₁, hN⟩ := hN μ Q hQ
  obtain ⟨k, P₂, -, hI⟩ := hI μ Q hQ
  refine ⟨max (max P₁ P₂) 2, le_max_of_le_right (by norm_num), fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨⟨hP1, hP2⟩, hP3⟩ := hP
  obtain ⟨η₁, hη₁, hN⟩ := hN Cst P hCst hP1
  obtain ⟨L, η₂, hL0, hη₂, hI⟩ := hI Cst P hCst hP2
  obtain ⟨η₃, hη₃, hst⟩ := exists_eta_of_eventually
    ((eventually_log_pow_mul_rpow_le L k (by norm_num : (499 / 1000 : ℝ) < 1 / 2)).and
    (eventually_prob C c P hC hc hP3)) hQ0
  refine ⟨min 1 (min η₁ (min η₂ η₃)), by positivity, ?_⟩
  rintro η ⟨hη0, hη⟩ R hR hS r hr x
  simp only [le_min_iff] at hη
  obtain ⟨hη1, k1, k2, k3⟩ := hη
  have hR1 : 1 ≤ R := (one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1 (by norm_num)).trans hR
  have hr0 : 0 < r := by linarith [hr.1]
  have hg := coupling_pos hη0 hQ0 r
  obtain ⟨g1, g2⟩ := hst η ⟨hη0, k3⟩ r
  have hN := hN η ⟨hη0, k1⟩ R hR hS r hr
  have hI := hI η ⟨hη0, k2⟩ R hR hS r hr
  set g := coupling η Q r with hgd
  have hε : g ^ (-(1 / 1000) : ℝ) * √g = tileEps g := by
    rw [sqrt_eq_rpow, ← rpow_add hg, tileEps]; norm_num
  have hε0 : 0 < tileEps g := rpow_pos_of_pos hg _
  have hsub : {b | ¬TileResidual 5000 g P η r x b} ⊆ ⋃ K : Fin 2 → Fin 3,
      ({b | ENNReal.ofReal (g ^ (-(1 / 1000) : ℝ) * √g) <
          residualNorm η r (subCentre x (3 * r) 3 K) b} ∪
        {b | ¬∀ y ∈ openSquare (subCentre x (3 * r) 3 K) r,
          ∀ y' ∈ openSquare (subCentre x (3 * r) 3 K) r,
            r * ‖residual η b r y - residual η b r y'‖ ≤ L * log g⁻¹ ^ k * √g *
              ((‖y - y'‖ / r) ^ (49 / 50 : ℝ) *
                max (‖y - y'‖ / r) (g ^ (P / 8)) ^ (1 / 50 : ℝ))}) := by
    intro b hb
    by_contra hc
    simp only [mem_iUnion, mem_union, mem_ofPred_eq, not_exists, not_or, not_lt, not_not] at hc
    refine hb (tileResidual_of Excess.LocalGauge.proof Bg.DivergenceMean.proof
      hη0 hr0 hg (fun K y hy => ?_)
      fun K y hy y' hy' => ((hc K).2 y hy y' hy').trans ?_)
    · have h := (hc K).1
      rw [hε] at h
      have := (Norms.holderNorm_bounds hr0 hε0.le h).1 y hy
      rwa [norm_smul, norm_of_nonneg hr0.le] at this
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [sqrt_eq_rpow]
      exact g1
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun K _ => (measure_union_le _ _).trans
    (add_le_add (hN (subCentre x (3 * r) 3 K) _ (by positivity))
      (hI (subCentre x (3 * r) 3 K)))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) g2)
  simp

end PlanarDrift
