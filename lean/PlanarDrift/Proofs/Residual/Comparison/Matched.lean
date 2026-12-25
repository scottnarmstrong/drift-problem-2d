module

public import PlanarDrift.Proofs.Residual.Comparison.Halo
public import PlanarDrift.Statements.Elliptic.Interior

/-! Target `Residual.Matched`: the first bound of Lemma 11.5 (i) and (11.6), §11.3,
from Proposition 6.7 for `χ - 1` in the square `3V`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Comparison

variable {μ : Measure Drift} {Q η P δ s r : ℝ} {N : ℕ} {X : Plane} {b d : Drift}

lemma setting_pos (h : QuotientSetting μ Q η P N δ s r X b d) : 0 < s ∧ 0 < r :=
  ⟨one_pos.trans_le h.one_le, one_pos.trans_le (h.one_le.trans h.le)⟩

lemma theta_mem (h : QuotientSetting μ Q η P N δ s r X b d) :
    0 < (s / r) ^ 2 ∧ (s / r) ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := setting_pos h
  exact ⟨by positivity, pow_le_one₀ (by positivity) ((div_le_one h2).2 h.le)⟩

lemma continuous_quotient (H : Gauges) (h : QuotientSetting μ Q η P N δ s r X b d) :
    Continuous (densityQuotient η b d r s X) :=
  (H.unit h.eta_pos (setting_pos h).2 (setting_pos h).1 b X).cont_quotient
    (H.unit_self h.eta_pos (setting_pos h).1 d X)

/-- The gradient of the quotient. -/
lemma exists_gradient (H : Gauges) (h : QuotientSetting μ Q η P N δ s r X b d) :
    ∃ p, ∀ (z : Plane) (l : ℝ), IsH1 (openSquare z l) (densityQuotient η b d r s X) p :=
  (H.unit h.eta_pos (setting_pos h).2 (setting_pos h).1 b X).exists_quotient
    (H.unit_self h.eta_pos (setting_pos h).1 d X)

/-- What the two propositions of Section 6 need in the square `3V`; `θ = (s/r)²`. -/
structure Ready (Cₑ σ θ δ : ℝ) (ρ k χ : Plane → ℝ) (e : Plane → Plane) (y : Plane)
    (p : Plane → Plane) : Prop where
  coeff : IsCoeff (openSquare y 3) ρ (-k)
  excess_le : excess y 3 ρ (-k) σ ≤ ENNReal.ofReal (Cₑ * δ)
  residual_le : holderNorm (1 / 8) y 3 e ≤ ENNReal.ofReal (Cₑ * δ)
  source_le : posNorm (1 / 10) y 3 (fun u => (1 - θ) • e u) ≤ ENNReal.ofReal (Cₑ * ((1 - θ) * δ))
  gradient : IsH1Loc (openSquare y 3) (fun u => χ u - 1) p
  equation : IsPerturbedSol (openSquare y 3) ρ (-k) e (1 - θ) θ (-θ) (fun u => (1 - θ) • e u)
    (fun u => χ u - 1) p

theorem exists_ready (H : Gauges) (hA : CG.Affine.Stmt) (hT : TK.Ratio.Stmt) :
    ∃ Cₑ : ℝ, 1 ≤ Cₑ ∧ ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s r : ℝ) (X : Plane)
      (b d : Drift), QuotientSetting μ Q η P N δ s r X b d → ∀ (y : Plane) (p : Plane → Plane),
      openSquare y 3 ⊆ openSquare 0 N → IsH1 (openSquare y 3) (densityQuotient η b d r s X) p →
      Ready Cₑ (runningDiffusivity μ η s) ((s / r) ^ 2) δ (rescale X s (density η d s))
        (rescale X s (stream η d s)) (densityQuotient η b d r s X)
        (rescale X s (s • residual η d s)) y p := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_excess_le hA
  obtain ⟨C₂, hC₂, h2⟩ :=
    TK.PosOfDecay.proof (1 / 10) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C₁ + 4 * C₂ + 4, by linarith, fun μ Q η P N δ s r X b d h y p hy hp => ?_⟩
  obtain ⟨hs, hr⟩ := setting_pos h
  obtain ⟨hθ0, hθ1⟩ := theta_mem h
  have hδ := h.delta_pos.le
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h.three_le
  have G' := H.unit_self h.eta_pos hs d X
  have hco := G'.isCoeff (openSquare y 3)
  have hσ : 0 < runningDiffusivity μ η s := by linarith [h.diffusivity.1]
  have hres := ((residual_bounds h.completion.good hs h.three_le hδ).2 y 3 (by norm_num) hN3
    hy).holderNorm_le (by norm_num) (by positivity)
  refine ⟨hco.neg, ?_, hres.trans (ENNReal.ofReal_le_ofReal (by nlinarith)), ?_, ?_, ?_⟩
  · rw [Coarse.excess_neg]
    exact (h1 μ Q η P N δ s X d h.completion.good hs h.three_le hδ hσ y hy hco).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith))
  · have h3 := (h2 Plane y 3 (by norm_num) (rescale X s (s • residual η d s))).2
    have e := Norms.posNorm_const_smul (z := y) (l := 3) (1 / 10) (1 - (s / r) ^ 2)
      (rescale X s (s • residual η d s))
    rw [e, Real.enorm_of_nonneg (by linarith)]
    refine (mul_le_mul_right (h3.trans (mul_le_mul_right hres _)) _).trans ?_
    rw [← ENNReal.ofReal_mul hC₂.le, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : 0 ≤ (1 - (s / r) ^ 2) * δ := mul_nonneg (by linarith) hδ
    nlinarith
  · have hfin := finite_of_bounded (Spaces.isBounded_openSquare y 3)
    exact isH1Loc_of_isH1 ((hp.sub (IsH1.const (1 : ℝ))).congr_ae (.of_forall fun x => by simp)
      (.of_forall fun x => by simp))
  · exact Residual.QuotientEquation.proof_of H.aff H.dens H.resid H.diver H.curr hT η r s b d X
      (halo N s X) (openSquare y 3) p h.eta_pos hs h.le (Spaces.isOpen_openSquare _ _)
      h.completion.agree (Spaces.isOpen_openSquare _ _) (Spaces.isBounded_openSquare _ _)
      (fun u hu => (mem_halo hs u).2 (hy hu)) hp

theorem _root_.PlanarDrift.Residual.Matched.proof_of (hA : Gauge.Affine.Stmt)
    (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) (hV : Gauge.Divergence.Stmt)
    (hC : Gauge.Current.Stmt) (hE : CG.Affine.Stmt) (hT : TK.Ratio.Stmt)
    (hI : TK.Interior.Stmt) : Residual.Matched.Stmt := by
  have H : Gauges := ⟨hA, hD, hR, hV, hC⟩
  obtain ⟨Cₑ, hCₑ, h1⟩ := exists_ready H hE hT
  obtain ⟨C, hC, h2⟩ := hI 1
  refine ⟨Cₑ⁻¹, C * Cₑ * Cₑ, by positivity, by positivity,
    fun μ Q η P N δ s r X b d h hδ₁ y p M hy hp hM hM' => ?_⟩
  have hR := h1 μ Q η P N δ s r X b d h y p hy hp
  obtain ⟨hθ0, hθ1⟩ := theta_mem h
  have hδ := h.delta_pos.le
  have hE1 : Cₑ * δ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hδ₁ (by linarith : 0 ≤ Cₑ)
    rwa [mul_inv_cancel₀ (by linarith)] at this
  set t := 1 - (s / r) ^ 2 with ht
  have ht0 : 0 ≤ t := by linarith
  have htδ : 0 ≤ t * δ := mul_nonneg ht0 hδ
  have key := h2 y 1 (runningDiffusivity μ η s) (Cₑ * δ) _ _ _ one_pos
    (by simpa only [mul_one] using hR.coeff) h.diffusivity (by positivity) hE1
    (by simpa only [mul_one] using hR.excess_le)
    (by simpa only [mul_one, ENNReal.ofReal_one, one_mul] using
      hR.residual_le.trans (ENNReal.ofReal_le_ofReal hE1))
    t ((s / r) ^ 2) (-(s / r) ^ 2) (by rw [abs_of_nonneg ht0]; linarith)
    (by rw [abs_of_pos hθ0]; linarith)
    (by rw [neg_eq_neg_one_mul, abs_mul, abs_of_pos hθ0]; norm_num; linarith)
    _ _ p (M + Cₑ * (t * δ)) (by positivity) (by simpa only [mul_one] using hR.gradient)
    (by simpa only [mul_one] using hR.equation)
    (by
      simp only [mul_one, ENNReal.ofReal_one, one_mul]
      rw [ENNReal.ofReal_add hM (by positivity)]
      exact add_le_add hM' hR.source_le)
  simp only [mul_one, ENNReal.ofReal_one, one_mul] at key
  obtain ⟨k1, k2⟩ := key
  have hW : C * (M + Cₑ * (t * δ)) ≤ C * Cₑ * Cₑ * (M + t * δ) := by
    have h3 : M + Cₑ * (t * δ) ≤ Cₑ * (M + t * δ) := by nlinarith
    have h4 : Cₑ * (M + t * δ) ≤ Cₑ * (Cₑ * (M + t * δ)) :=
      le_mul_of_one_le_left (by positivity) hCₑ
    calc _ ≤ C * (Cₑ * (Cₑ * (M + t * δ))) := mul_le_mul_of_nonneg_left (h3.trans h4) hC.le
      _ = _ := by ring
  have hW0 : 0 ≤ C * (M + Cₑ * (t * δ)) := by positivity
  refine ⟨?_, ?_, k2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have h5 : avgNorm ∞ y 2 (fun u => densityQuotient η b d r s X u - 1) ≤
        ENNReal.ofReal (C * (M + Cₑ * (t * δ))) :=
      (le_add_right (le_add_right le_rfl)).trans k1
    exact fun u hu => (Norms.abs_le_of_avgNorm_top (by norm_num) hW0
      ((continuous_quotient H h).sub continuous_const).continuousOn h5 u hu).trans hW
  · refine le_trans ?_ (k1.trans (ENNReal.ofReal_le_ofReal hW))
    refine le_trans ?_ (le_add_right (le_add_left le_rfl))
    rw [funNorm]
    refine le_trans ?_ le_add_self
    exact le_mul_of_one_le_left' (by simp)
  · have h3 : M + Cₑ * (t * δ) ≤ Cₑ * (M + t * δ) := by nlinarith
    calc _ ≤ C * (Cₑ * δ) * (Cₑ * (M + t * δ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring

end PlanarDrift.Comparison
