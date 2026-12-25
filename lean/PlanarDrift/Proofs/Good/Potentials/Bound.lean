module

public import PlanarDrift.Proofs.Good.Potentials.Dirichlet

/-! Targets `Good.PotentialBound` (Lemma 8.7, first part, §8.3, proof §8.3) and
`Good.UnitSolution` ((8.6), §8.4). For the first one a single square suffices in
Proposition 6.7: with `L = l/3` the bound holds in the square of side `2l/3`, which contains `½□`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

open GoodExit (integral_residual_test)

namespace GoodPot

open Norms
open Spaces hiding isOpen_openSquare isBounded_openSquare

variable {U : Set Plane} {r : ℝ} {β e : Plane → Plane} {ρ k : Plane → ℝ}

/-- An essential bound in a square from the norm `avgNorm ∞`. -/
theorem ae_abs_le_of_avgNorm_top {z : Plane} {l M : ℝ} (hM : 0 ≤ M)
    {f : Plane → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (openSquare z l)))
    (h : avgNorm ∞ z l f ≤ ENNReal.ofReal M) :
    ∀ᵐ x ∂volume.restrict (openSquare z l), |f x| ≤ M := by
  have h1 : ∀ᵐ x ∂squareMeasure z l, ‖f x‖ₑ ≤ ENNReal.ofReal M := by
    have hf' : AEStronglyMeasurable f (squareMeasure z l) := hf.smul_measure _
    rw [avgNorm, eLpNorm_exponent_top hf'] at h
    exact (enorm_ae_le_eLpNormEssSup f _).mono fun x hx => hx.trans h
  have h2 : volume.restrict (openSquare z l) ≪ squareMeasure z l := by
    refine Measure.absolutelyContinuous_smul ?_
    exact ENNReal.inv_ne_zero.2 (Spaces.volume_openSquare_ne_top z l)
  filter_upwards [h2.ae_le h1] with x hx
  rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff hM, ofReal_norm]
  exact hx

/-- The norm of a constant function. -/
theorem posNorm_const {z : Plane} {l : ℝ} (hl : 0 < l) (s : ℝ) :
    posNorm s z l (fun _ => (1 : ℝ)) ≤ 1 := by
  have := isProbabilityMeasure_squareMeasure (z := z) hl
  have h1 : avgNorm 2 z l (fun _ => (1 : ℝ)) = 1 := by
    simp [avgNorm, eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _)]
  have h2 : fracSq s z l (fun _ => (1 : ℝ)) = 0 := by
    have h3 : (fun _ : Plane => (1 : ℝ)) =
        fun x => (fun _ : Plane => (1 : ℝ)) x - (0 : ℝ) := by simp
    have h4 := NormsGrid.fracSq_sub_const (z := z) hl s (1 : ℝ) (g := fun _ => (1 : ℝ))
      (have := Spaces.isFiniteMeasure_openSquare z l; memLp_const 1)
    rw [← h4]
    simp [fracSq, avgNorm, cellMean]
  rw [posNorm, h1, h2]
  simp

end GoodPot

open GoodPot Norms

/-- Lemma 8.7, first part, §8.3. -/
theorem Good.PotentialBound.proof_of (hR : Good.ResidualNorms.Stmt) :
    Good.PotentialBound.Stmt := by
  obtain ⟨δ₀, C, hδ₀, hδ₀1, hC, H⟩ := exists_square_bounds TK.Dual.proof TK.DualZero.proof
    TK.NormsSource.proof hR TK.FunToPos.proof
  obtain ⟨C₁, hC₁, H1⟩ := TK.NormsSource.proof (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, H2⟩ := TK.Interior.proof 1
  refine ⟨δ₀, C₂ * (C + C₁), hδ₀, by positivity, ?_⟩
  intro η b ρ k e σ r δ z l h hδ g q A hg hq hA hsrc ζ p hζ heq
  have hl := h.side_pos
  have hδ0 := h.delta_pos
  have hδ1 : δ ≤ 1 := hδ.trans hδ₀1
  have h1 := (H η b ρ k e σ r δ z l h hδ g q A hg hq hA hsrc ζ p hζ (.inr heq)).1
  obtain ⟨g₁, hg₁, hgn, hge⟩ := H1 z l A hl hA (fun x => -g x) q hg.neg hq (by
    refine le_trans (le_of_eq ?_) hsrc
    congr 1
    funext φ s
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [inner_neg_left]
    ring)
  have hl3 : 3 * (l / 3) = l := by ring
  have key := (H2 z (l / 3) σ δ ρ (-k) e (by positivity) (by rw [hl3]; exact h.gauge.isCoeff.neg)
    h.sigma_mem hδ0.le hδ1 (by rw [hl3, Coarse.excess_neg]; exact excess_square h) ?_ 1 0 0
    (by norm_num) (by norm_num) (by norm_num) (fun x => (-1 : ℝ) • g₁ x) ζ p ((C + C₁) * A)
    (by positivity) ?_ ?_ ?_).1
  · have h2 : avgNorm ∞ z (2 * (l / 3)) ζ ≤ ENNReal.ofReal (C₂ * ((C + C₁) * A)) :=
      (le_add_right le_self_add).trans key
    have h3 := ae_abs_le_of_avgNorm_top (by positivity)
      (hζ.memLp.aestronglyMeasurable.mono_set (openSquare_mono z (by linarith))) h2
    refine (ae_restrict_of_ae_restrict_of_subset (openSquare_mono z (by linarith)) h3).mono
      fun x hx => hx.trans_eq (by ring)
  · rw [hl3]
    calc _ ≤ ENNReal.ofReal (l / 3) * ENNReal.ofReal (δ / l) := by
          gcongr; exact holderNorm_residual h
      _ = ENNReal.ofReal (δ / 3) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  · rw [hl3]
    exact fun z' l' hz => IsH1.mono (isOpen_openSquare z' l') (subset_closure.trans hz) hζ.toIsH1
  · rw [hl3]
    intro φ hφ
    have i1 := integrable_mul_test hq hφ
    have i2 := integrable_inner_test hg hφ
    have i3 := integrable_inner_test (memLp_smul_residual h.memLp_residual hζ.memLp) hφ
    have i4 := integrable_inner_test hg₁ hφ
    have e1 := hge φ _ (hφ.isH10)
    have e2 := heq φ hφ
    simp only [zero_mul, add_zero, zero_sub, sub_zero, one_mul, inner_add_left,
      inner_neg_left, real_inner_smul_left] at e1 e2 ⊢
    rw [e2]
    have i5 : Integrable (fun x => -⟪g x, ∇ φ x⟫ + q x * φ x) (volume.restrict (openSquare z l)) :=
      i2.neg.add i1
    have e3 : ∫ x in openSquare z l, (q x * φ x - (ζ x * ⟪e x, ∇ φ x⟫ + ⟪g x, ∇ φ x⟫)) =
        (∫ x in openSquare z l, (-⟪g x, ∇ φ x⟫ + q x * φ x)) -
          ∫ x in openSquare z l, ζ x * ⟪e x, ∇ φ x⟫ := by
      simp only [real_inner_smul_left] at i3
      rw [← integral_sub i5 i3]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    simp only [real_inner_smul_left] at i3
    rw [e3, e1, ← integral_sub i4 i3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    ring
  · rw [hl3, posNorm_const_smul]
    have h2 : avgNorm 2 z l ζ ≤ ENNReal.ofReal (C * A) := le_self_add.trans h1
    have h3 : ENNReal.ofReal (l / 3) * (‖(-1 : ℝ)‖ₑ * posNorm (1 / 10) z l g₁) ≤
        ENNReal.ofReal (C₁ * A) := by
      rw [enorm_neg, enorm_one, one_mul]
      refine le_trans ?_ hgn
      gcongr
      linarith
    refine (add_le_add h2 h3).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- (8.6), §8.4. -/
theorem Good.UnitSolution.proof_of (hE : Good.PotentialExists.Stmt) (hB : Good.PotentialBound.Stmt)
    (hR : Good.ResidualNorms.Stmt) : Good.UnitSolution.Stmt := by
  obtain ⟨δ₀, C, hδ₀, hC, H⟩ := hB
  obtain ⟨C₁, hC₁, hR⟩ := hR
  refine ⟨δ₀, C * C₁, hδ₀, by positivity, ?_⟩
  intro η b ρ k e σ r δ z l h hδ
  have hl := h.side_pos
  have hδ0 := h.delta_pos
  have hU := isOpen_openSquare z l
  have hfin := Spaces.isFiniteMeasure_openSquare z l
  have he := h.memLp_residual
  have he2 : MemLp e 2 (volume.restrict (openSquare z l)) := he.mono_exponent le_top
  -- the source `∇·𝐞`
  have hq : MemLp (fun x => (r ^ 2)⁻¹ * (ρ x - 1)) ∞ (volume.restrict (openSquare z l)) :=
    ((DirichletAux.memLp_rho h.gauge.isCoeff).sub (memLp_const 1)).const_mul _
  have hq2 : MemLp (fun x => (r ^ 2)⁻¹ * (ρ x - 1)) 2 (volume.restrict (openSquare z l)) :=
    hq.mono_exponent le_top
  have hdiv : ∀ φ s, IsH10 (openSquare z l) φ s →
      ∫ x in openSquare z l, (r ^ 2)⁻¹ * (ρ x - 1) * φ x = ∫ x in openSquare z l, ⟪-e x, s x⟫ := by
    intro φ s hφ
    have h1 := DirichletAux.eq_of_isTest he2 (MemLp.zero (ε := Plane)) hq2 (MemLp.zero (ε := ℝ))
      (fun ψ hψ => by simpa using integral_residual_test hU h.gauge h.length_pos hψ) hφ
    have i1 : Integrable (fun x => (r ^ 2)⁻¹ * (ρ x - 1) * φ x)
        (volume.restrict (openSquare z l)) := hq2.integrable_mul hφ.memLp
    rw [integral_add (integrable_inner he2 hφ.gradMemLp) i1] at h1
    simp only [Pi.zero_apply, zero_mul, inner_zero_left, sub_self, integral_zero] at h1
    simp only [inner_neg_left, integral_neg]
    linarith
  have hsrc : sourceNorm (1 / 10) z l (source z l 0 fun x => (r ^ 2)⁻¹ * (ρ x - 1)) ≤
      ENNReal.ofReal (C₁ * δ) := by
    have h1 : divNorm (1 / 10) z l (fun x => (1 : ℝ) • e x) ≤ ENNReal.ofReal (C₁ * δ) := by
      refine ((hR e z l (δ / l) hl (by positivity) (holderNorm_residual h)).1 (fun _ => 1)
        (memLp_const 1)).trans ?_
      rw [show l * (δ / l) = δ by field_simp]
      exact mul_le_of_le_one_right' (posNorm_const hl _)
    refine sourceNorm_le (by positivity) fun φ s hφ => ?_
    have h2 := le_of_divNorm_le hl (by positivity) h1 (IsH10.neg hφ)
    have e4 : (funNorm (1 / 10) z l (-φ) (-s)).toReal ≤ (funNorm (1 / 10) z l φ s).toReal := by
      refine ENNReal.toReal_mono (funNorm_ne_top hl _ hφ.toIsH1) ?_
      simpa [Pi.neg_def] using funNorm_const_mul_le hl (1 / 10) (-1) φ s
    have h3 : source z l 0 (fun x => (r ^ 2)⁻¹ * (ρ x - 1)) φ s =
        ∫ x in openSquare z l, ⟪(1 : ℝ) • e x, (-s) x⟫ := by
      simpa [source] using hdiv φ s hφ
    rw [h3]
    exact h2.trans (mul_le_mul_of_nonneg_left e4 (by positivity))
  obtain ⟨ζ, p, hζc, hζ, heq, -⟩ := hE (openSquare z l) η b ρ k e r 0 hU
      (Spaces.isBounded_openSquare z l)
    h.eta_pos h.measurable h.norm_le h.length_pos h.gauge he le_rfl _ hq
  have hb := H η b ρ k e σ r δ z l h hδ 0 _ (C₁ * δ) MemLp.zero hq2 (by positivity) hsrc ζ p hζ heq
  have h1 : IsH1 (openSquare z l) (fun x => ζ x + 1) p := by
    simpa [Pi.add_def] using IsH1.add hζ.toIsH1 (IsH1.const 1)
  refine ⟨fun x => ζ x + 1, p, hζc.add continuousOn_const, h1, by simpa using hζ,
    fun φ hφ => ?_, fun x hx => ?_⟩
  · have i1 := integrable_mul_test hq2 hφ
    have i2 := integrable_inner_test (memLp_smul_residual he hζ.memLp) hφ
    have i3 := integrable_inner_test he2 hφ
    have e1 := heq φ hφ
    have e2 := hdiv φ _ (hφ.isH10)
    simp only [Pi.zero_apply, zero_mul, sub_zero, add_zero, zero_sub, inner_neg_left,
      integral_neg] at e1 e2 ⊢
    rw [e1, integral_sub i1 i2, e2, ← neg_add', ← integral_add i3 i2]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [real_inner_smul_left]
    ring
  · have hc : ContinuousOn (fun x => C * C₁ * δ - |ζ x|) (openSquare z (1 / 2 * l)) :=
      continuousOn_const.sub (hζc.mono (openSquare_mono z (by linarith))).abs
    have := nonneg_of_ae_nonneg (isOpen_openSquare z _) hc
      (hb.mono fun y hy => by linarith) x hx
    simp only [add_sub_cancel_right]
    linarith

end PlanarDrift
