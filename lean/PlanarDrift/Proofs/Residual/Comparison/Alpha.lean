module

public import PlanarDrift.Proofs.Residual.Comparison.Iterate
public import PlanarDrift.Proofs.Residual.Comparison.Products
public import PlanarDrift.Proofs.Residual.Comparison.QuotientMean

/-! Targets `Residual.Alpha` and `Residual.ComparisonDensity`: `sup |χ - 1| ≤ C (D + δ)` in the
square of side `8`, §11.3, by an iteration over concentric squares. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Comparison

variable {μ : Measure Drift} {Q η P δ s r : ℝ} {N : ℕ} {X : Plane} {b d : Drift}

lemma ckTest_of_testAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {l : ℝ} {y : Plane}
    {φ : Plane → F} (h : IsTestAt l y φ) (hl : 1 ≤ l) {n : ℕ} (hn : n ≤ 10) :
    IsCkTest n 1 (openSquare y (2 * l)) 1 φ := by
  have hb : Metric.ball y l ⊆ openSquare y (2 * l) := fun x hx i => by
    rw [mem_ball_iff_norm] at hx
    have := PiLp.norm_apply_le (x - y) i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at this
    linarith
  refine ⟨h.contDiff.of_le (by exact_mod_cast le_top), ?_, h.support.trans hb, fun j hj x => ?_⟩
  · exact (isCompact_closedBall y l).of_isClosed_subset (isClosed_tsupport _)
      (h.support.trans Metric.ball_subset_closedBall)
  · rw [one_pow, one_mul]
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hl)).trans
      (h.bound j (hj.trans hn) x)

lemma ckTest_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {U : Set Plane}
    {B a : ℝ} {φ : Plane → F} (h : IsCkTest n 1 U B φ) (ha : 0 ≤ a) :
    IsCkTest n 1 U (a * B) fun x => a • φ x := by
  refine ⟨h.contDiff.const_smul a, h.compact.smul_left (f := fun _ => a), ?_, fun j hj x => ?_⟩
  · exact subset_trans (closure_mono fun u hu => right_ne_zero_of_smul hu) h.support
  · have e : (fun x => a • φ x) = a • φ := rfl
    rw [e, iteratedFDeriv_const_smul_apply (h.contDiff.contDiffAt.of_le (by exact_mod_cast hj)),
      norm_smul, Real.norm_of_nonneg ha]
    have := mul_le_mul_of_nonneg_left (h.bound j hj x) ha
    linarith

/-- The kernel of `Residual.QuotientMean` as a test function. -/
lemma kernel_test {C : ℝ} (hC : 0 < C) {y : Plane} {Φ : Plane → ℝ}
    (h : IsTestAt 1 y fun u => C⁻¹ * Φ u) : IsCkTest 1 1 (openSquare y 2) C Φ := by
  have h1 := ckTest_smul (ckTest_of_testAt h le_rfl (n := 1) (by norm_num)) hC.le
  have e : (fun x => C • (C⁻¹ * Φ x)) = Φ := funext fun u => mul_inv_cancel_left₀ hC.ne' _
  rwa [e, mul_one, mul_one] at h1

lemma negNorm_zero' (β : ℝ) (y : Plane) (l : ℝ) : negNorm β y l (0 : Plane → Plane) ≤ 0 := by
  simp [negNorm]

/-- The averages of `ρ^♯ - 1`. -/
theorem exists_density_average (H : Gauges) : ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Drift) (Q η P : ℝ)
    (N : ℕ) (δ s r : ℝ) (X : Plane) (b d : Drift), QuotientSetting μ Q η P N δ s r X b d →
    ∀ (y : Plane), openSquare y 3 ⊆ openSquare 0 N → ∀ (ψ : Plane → ℝ) (B : ℝ),
      IsCkTest 1 1 (openSquare y 2) B ψ →
      |∫ u, (rescale X s (density η d s) u - 1) * ψ u| ≤ C * δ * B := by
  obtain ⟨C, hC, h2⟩ := exists_products_le
  refine ⟨C * 2, by positivity, fun μ Q η P N δ s r X b d h y hy ψ B hψ => ?_⟩
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h.three_le
  have hδ0 := h.delta_pos.le
  obtain ⟨hs, hr⟩ := setting_pos h
  have hres := (residual_bounds h.completion.good hs h.three_le hδ0).2 y 2 (by norm_num)
    (by linarith) ((square_two_subset y).trans hy)
  have := finite_of_bounded (Spaces.isBounded_openSquare y 2)
  have key := (h2 _ _ _ _ _ y (0 : Plane → Plane) (fun _ => 1) ψ (2 * δ) 1 B
    (H.unit_self h.eta_pos hs d X) hres (by positivity) zero_le_one
    (IsH1.const (1 : ℝ)) (fun _ _ => by simp) ((negNorm_zero' _ _ _).trans zero_le) hψ).1
  simp only [one_mul] at key
  linarith

/-- The mean value of `χ - 1` from the averages of `ρ_r`, §11.3. -/
lemma split_mean (H : Gauges) (h : QuotientSetting μ Q η P N δ s r X b d) {Φ : Plane → ℝ}
    (hΦ : Continuous Φ) (hc : HasCompactSupport Φ) :
    ∫ u, (densityQuotient η b d r s X u - 1) * Φ u =
      (∫ u, (rescale X s (density η b r) u - 1) * Φ u) -
      (∫ u, (densityQuotient η b d r s X u - 1) * (rescale X s (density η d s) u - 1) * Φ u) -
      ∫ u, (rescale X s (density η d s) u - 1) * Φ u := by
  obtain ⟨hs, hr⟩ := setting_pos h
  have G₁ := H.unit h.eta_pos hr hs b X
  have G₂ := H.unit_self h.eta_pos hs d X
  have cχ : Continuous fun u => densityQuotient η b d r s X u - 1 :=
    (continuous_quotient H h).sub continuous_const
  have c₁ : Continuous fun u => rescale X s (density η b r) u - 1 :=
    G₁.cont_rho.sub continuous_const
  have c₂ : Continuous fun u => rescale X s (density η d s) u - 1 :=
    G₂.cont_rho.sub continuous_const
  have int : ∀ {g : Plane → ℝ}, Continuous g → Integrable fun u => g u * Φ u := fun hg =>
    (hg.mul hΦ).integrable_of_hasCompactSupport hc.mul_left
  have i1 := int c₁
  have i2 : Integrable fun u => (densityQuotient η b d r s X u - 1) *
      (rescale X s (density η d s) u - 1) * Φ u := int (cχ.mul c₂)
  have i3 := int c₂
  rw [← integral_sub i1 i2,
    ← integral_sub (f := fun u => (rescale X s (density η b r) u - 1) * Φ u -
      (densityQuotient η b d r s X u - 1) * (rescale X s (density η d s) u - 1) * Φ u)
      (i1.sub i2) i3]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have h0 := (G₂.rho_pos u).ne'
  have e : densityQuotient η b d r s X u * rescale X s (density η d s) u =
      rescale X s (density η b r) u := div_mul_cancel₀ _ h0
  simp only
  rw [← e]
  ring

lemma norm_le_of_mem {y : Plane} {L : ℝ} (h : y ∈ openSquare 0 L) : ‖y‖ ≤ L := by
  have h0 := h 0
  have h1 := h 1
  simp only [PiLp.zero_apply, sub_zero] at h0 h1
  have hL : 0 ≤ L := by linarith [abs_nonneg (y 0)]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨hL, ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)]

/-- The arithmetic of one step. -/
lemma step_arith {C₁ C₂ C₃ δ a t D i₀ i₁ i₂ i₃ f : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (ha : 0 ≤ a) (ht1 : t ≤ 1) (hD : 0 ≤ D)
    (hsm : (C₁ + C₂ * C₁) * δ ≤ 1 / 2)
    (h0 : |f - i₀| ≤ C₁ * δ * (a + t)) (e : i₀ = i₁ - i₂ - i₃) (h1 : |i₁| ≤ C₁ * D)
    (h2 : |i₂| ≤ C₂ * δ * (a + t * δ) * C₁) (h3 : |i₃| ≤ C₃ * δ * C₁) :
    |f| ≤ 1 / 2 * a + (C₁ + C₂ * C₁ + C₃ * C₁) * (D + δ) := by
  have p1 : (C₁ + C₂ * C₁) * δ * a ≤ 1 / 2 * a := mul_le_mul_of_nonneg_right hsm ha
  have p2 : C₁ * δ * t ≤ C₁ * δ := mul_le_of_le_one_right (by positivity) ht1
  have p3 : C₂ * δ * (t * δ) * C₁ ≤ C₂ * δ * C₁ := by
    have : t * δ ≤ 1 := (mul_le_mul_of_nonneg_right ht1 hδ).trans (by linarith)
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ C₂ * δ * C₁)
    linarith
  have p4 : 0 ≤ C₂ * C₁ * D + C₃ * C₁ * D := by positivity
  have a1 : |f| ≤ |f - i₀| + (|i₁| + |i₂| + |i₃|) := by
    have b1 := abs_add_le (f - i₀) i₀
    have b2 := abs_sub (i₁ - i₂) i₃
    have b3 := abs_sub i₁ i₂
    rw [sub_add_cancel] at b1
    rw [← e] at b2
    linarith
  linarith

theorem _root_.PlanarDrift.Residual.Alpha.proof_of (hA : Gauge.Affine.Stmt)
    (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) (hV : Gauge.Divergence.Stmt)
    (hC : Gauge.Current.Stmt) (hM : Residual.Matched.Stmt) (hQ : Residual.QuotientMean.Stmt)
    (hP : Residual.QuotientProducts.Stmt) : Residual.Alpha.Stmt := by
  have H : Gauges := ⟨hA, hD, hR, hV, hC⟩
  obtain ⟨δm, Cm, hδm, hCm, hm⟩ := hM
  obtain ⟨δ₁, C₁, c, hδ₁, hC₁, -, h1⟩ := hQ
  obtain ⟨δ₂, C₂, hδ₂, hC₂, h2⟩ := hP
  obtain ⟨C₃, hC₃, h3⟩ := exists_density_average H
  have hK : 0 < C₁ + C₂ * C₁ := by positivity
  refine ⟨min (min δm (min δ₁ δ₂)) (1 / (2 * (C₁ + C₂ * C₁))),
    400 * Cm + 2 * (C₁ + C₂ * C₁ + C₃ * C₁), by positivity, by positivity,
    fun μ Q η P N δ s r X b d D hs' hδ => ?_⟩
  have h := hs'.toQuotientSetting
  simp only [le_min_iff] at hδ
  obtain ⟨⟨hδm', hδ₁', hδ₂'⟩, hδK⟩ := hδ
  have hδ0 := h.delta_pos.le
  have hsm : (C₁ + C₂ * C₁) * δ ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδK
    linarith
  obtain ⟨hθ0, hθ1⟩ := theta_mem h
  have hN24 : (24 : ℝ) ≤ N := by exact_mod_cast hs'.large
  set E := Real.exp (-((N : ℝ) / 16)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set Rn := avgNorm 4 X (N * s) (density η b r) with hRn
  have htail := hs'.average.tail
  have hfin : Rn ≠ ∞ := by
    intro htop
    rw [← hRn, htop, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hE0).ne'] at htail
    exact absurd htail (by simp)
  have hR0 : 0 ≤ Rn.toReal := ENNReal.toReal_nonneg
  have hRD : E * (1 + Rn.toReal) ≤ D := by
    rw [← hRn, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one hR0, ← ENNReal.ofReal_mul hE0.le] at htail
    have h0 : 0 < E * (1 + Rn.toReal) := by positivity
    rcases le_or_gt D 0 with h1 | h1
    · rw [ENNReal.ofReal_of_nonpos h1] at htail
      exact absurd (ENNReal.ofReal_pos.2 h0) (not_lt.2 htail)
    · exact (ENNReal.ofReal_le_ofReal_iff h1.le).1 htail
  have hD0 : 0 ≤ D := le_trans (by positivity) hRD
  have cχ := (continuous_quotient H h).sub (continuous_const (y := (1 : ℝ)))
  have hG : avgNorm 4 X (N * s) (fun y => (density η d s y)⁻¹) ≤
      ENNReal.ofReal (Real.exp (N / 100)) := by
    refine (moments_le h.completion.good).2.trans (ENNReal.ofReal_le_ofReal ?_)
    refine (le_abs_self _).trans ((Real.abs_rpow_le_exp_log_mul _ _).trans (Real.exp_le_exp.2 ?_))
    have := hs'.log_le
    rw [Real.log_inv] at this
    linarith
  have crude := crude_sup (fun μ Q η P N δ s r X b d h hδ y p M a1 a2 a3 a4 =>
    (hm μ Q η P N δ s r X b d h hδ y p M a1 a2 a3 a4).1) H h hδm' hR0 (Real.exp_pos _).le
    (ENNReal.ofReal_toReal hfin).ge hG
  have key := iterate_squares (f := fun u => densityQuotient η b d r s X u - 1)
    (κ := 1 / 2) (c := (C₁ + C₂ * C₁ + C₃ * C₁) * (D + δ))
    (c' := 2 * ((C₁ + C₂ * C₁ + C₃ * C₁) * (D + δ))) (by norm_num) (by linarith) (by positivity)
    (by have := mul_nonneg (by linarith : 0 ≤ 1 - (s / r) ^ 2) hδ0; positivity)
    (fun L hL hLT a ha hsup y hy => ?_) crude (N / 8) 8 le_rfl
    (by linarith [(nat_div_bounds N).2])
  · intro u hu
    refine (key u hu).trans ?_
    have c1 := crude_factor N
    rw [← hE] at c1
    have c0 : (0 : ℝ) < (1 / 2) ^ (N / 8) := by positivity
    have c2 : (1 / 2 : ℝ) ^ (N / 8) ≤ 1 / 2 ^ (N / 8) * (N * Real.exp (N / 100)) := by
      rw [← one_div_pow]
      refine le_mul_of_one_le_right c0.le ?_
      have := Real.one_le_exp (by positivity : 0 ≤ (N : ℝ) / 100)
      nlinarith
    rw [← one_div_pow] at c2
    have c3 : (1 - (s / r) ^ 2) * δ ≤ 1 :=
      (mul_le_mul (by linarith) h.delta_le hδ0 zero_le_one).trans_eq (one_mul 1)
    have c4 : (1 / 2 : ℝ) ^ (N / 8) * (1 + N * (Rn.toReal * Real.exp (N / 100)) +
        (1 - (s / r) ^ 2) * δ) ≤ 400 * D := by
      have e1 : (1 / 2 : ℝ) ^ (N / 8) * (N * (Rn.toReal * Real.exp (N / 100))) ≤
          Rn.toReal * (200 * E) := by
        have := mul_le_mul_of_nonneg_left c1 hR0
        linarith
      have e2 := mul_le_mul_of_nonneg_left c3 c0.le
      have e3 : 0 ≤ Rn.toReal * (200 * E) := by positivity
      linarith
    have c5 := mul_le_mul_of_nonneg_left c4 hCm.le
    have c6 : 0 ≤ Cm * δ := by positivity
    linarith
  · have hy3 : openSquare y 3 ⊆ openSquare 0 (L + 4) := Norms.square_subset_of_mem hy (by linarith)
    have hy3' : openSquare y 3 ⊆ openSquare 0 N := Norms.square_subset_of_mem hy (by linarith)
    have hav := avgNorm_le_of_sup (by norm_num) cχ fun u hu => hsup u (hy3 hu)
    obtain ⟨Φ, -, f1, -, -, f4⟩ := h1 μ Q η P N δ s r X b d h hδ₁' y a hy3' ha hav
    have hΦ := kernel_test hC₁ f1
    have q1 := hs'.average.average y ((norm_le_of_mem hy).trans (by linarith)) _ f1
    have q1' : |∫ u, (rescale X s (density η b r) u - 1) * Φ u| ≤ C₁ * D := by
      have e : ∫ u, (rescale X s (density η b r) u - 1) * (C₁⁻¹ * Φ u) =
          C₁⁻¹ * ∫ u, (rescale X s (density η b r) u - 1) * Φ u := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun u => by simp only; ring)
      rw [e, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ hC₁] at q1
      exact q1
    have q2 := (h2 μ Q η P N δ s r X b d h hδ₂' y a hy3' ha hav Φ C₁ hΦ).1
    have q3 := h3 μ Q η P N δ s r X b d h y hy3' Φ C₁ hΦ
    exact step_arith hC₁ hC₂ hC₃ hδ0 h.delta_le ha (by linarith) hD0 hsm f4
      (split_mean H h (hΦ.contDiff.continuous) hΦ.compact) q1' q2 q3

/-- Lemma 11.6 (iii). -/
theorem _root_.PlanarDrift.Residual.ComparisonDensity.proof_of (hA : Gauge.Affine.Stmt)
    (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) (hV : Gauge.Divergence.Stmt)
    (hC : Gauge.Current.Stmt) (hα : Residual.Alpha.Stmt) :
    Residual.ComparisonDensity.Stmt := by
  have H : Gauges := ⟨hA, hD, hR, hV, hC⟩
  obtain ⟨δ₀, C, hδ₀, hC, h1⟩ := hα
  refine ⟨δ₀, 1 + C, hδ₀, by positivity, fun μ Q η P N δ s r X b d D hs' hδ y hy => ?_⟩
  have h := hs'.toQuotientSetting
  obtain ⟨hs, hr⟩ := setting_pos h
  have G₂ := H.unit_self h.eta_pos hs d X
  have hu : s⁻¹ • (y - X) ∈ openSquare 0 8 := by
    intro i
    have := hy i
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, sub_zero, smul_eq_mul]
    rw [abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_lt_iff₀ hs]
    linarith
  have hy' : X + s • s⁻¹ • (y - X) = y := by
    rw [smul_inv_smul₀ hs.ne']; abel
  have k := h1 μ Q η P N δ s r X b d D hs' hδ _ hu
  have hpos := G₂.rho_pos (s⁻¹ • (y - X))
  simp only [densityQuotient, rescale, hy'] at k hpos
  have hD0 : 0 ≤ D := (abs_nonneg _).trans
    (hs'.average.average 0 (by simp) (0 : Plane → ℝ)
      ⟨contDiff_const, by simp [tsupport], fun j _ y => by simp⟩)
  have k2 := (abs_le.1 k).2
  rw [sub_le_iff_le_add, div_le_iff₀ hpos] at k2
  refine k2.trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
  nlinarith [h.delta_le]

end PlanarDrift.Comparison
