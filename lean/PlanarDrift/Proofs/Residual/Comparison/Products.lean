module

public import PlanarDrift.Proofs.Residual.Comparison.Matched
import PlanarDrift.Proofs.Bg.Basic.Gradient
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Targets `Residual.QuotientProducts` and `Residual.QuotientField`: Lemma 11.5 (ii) and (iii),
§11.3, proofs §11.3. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Comparison

open Spaces

/-! ### Test functions -/

section Tests

variable {U : Set Plane} {B : ℝ}

lemma ckTest_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {ψ : Plane → F}
    (h : IsCkTest n 1 U B ψ) (hn : 1 ≤ n) :
    (∀ x, ‖ψ x‖ ≤ B) ∧ ∀ x, ‖fderiv ℝ ψ x‖ ≤ B := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · simpa using h.bound 0 (Nat.zero_le _) x
  · have := h.bound 1 hn x
    rwa [one_pow, one_mul, norm_iteratedFDeriv_one] at this

lemma ckTest_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {ψ : Plane → F}
    (h : IsCkTest n 1 U B ψ) : 0 ≤ B := by
  have := h.bound 0 (Nat.zero_le _) 0
  exact le_trans (by positivity) this

lemma ckTest_one {g : Plane → ℝ} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g)
    (h3 : tsupport g ⊆ U) (h4 : ∀ x, ‖g x‖ ≤ B) (h5 : ∀ x, ‖fderiv ℝ g x‖ ≤ B) :
    IsCkTest 1 1 U B g := by
  refine ⟨by exact_mod_cast h1, h2, h3, fun j hj x => ?_⟩
  rw [one_pow, one_mul]
  interval_cases j
  · simpa using h4 x
  · rw [norm_iteratedFDeriv_one]; exact h5 x

lemma snd_le {φ : Plane → Plane} (h : IsCkTest 2 1 U B φ) (x w : Plane) :
    ‖fderiv ℝ (fderiv ℝ φ) x w‖ ≤ B * ‖w‖ := by
  have := h.bound 2 le_rfl x
  rw [one_pow, one_mul, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right this (norm_nonneg _))

lemma ckTest_divergence {φ : Plane → Plane} (h : IsCkTest 2 1 U B φ) :
    IsCkTest 1 1 U (2 * B) (divergence φ) := by
  have h0 : ContDiff ℝ 2 φ := by exact_mod_cast h.contDiff
  have h1 := (ckTest_bounds h (by norm_num)).2
  refine ckTest_one (contDiff_divergence h0) (hasCompactSupport_div h.compact)
    ((tsupport_divergence φ).trans h.support) (fun x => ?_) fun x => ?_
  · refine (norm_add_le _ _).trans ?_
    linarith [Lines.norm_entry_le (fderiv ℝ φ x) 0 0, Lines.norm_entry_le (fderiv ℝ φ x) 1 1, h1 x]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [ckTest_nonneg h]) fun w => ?_
    rw [fderiv_divergence h0]
    refine (norm_add_le _ _).trans ?_
    linarith [Lines.norm_entry_le (fderiv ℝ (fderiv ℝ φ) x w) 0 0,
      Lines.norm_entry_le (fderiv ℝ (fderiv ℝ φ) x w) 1 1, snd_le h x w]

lemma ckTest_curl {φ : Plane → Plane} (h : IsCkTest 2 1 U B φ) :
    IsCkTest 1 1 U (2 * B) (curl φ) := by
  have h0 : ContDiff ℝ 2 φ := by exact_mod_cast h.contDiff
  have h1 := (ckTest_bounds h (by norm_num)).2
  refine ckTest_one (contDiff_curl h0) (hasCompactSupport_curl h.compact)
    ((tsupport_curl φ).trans h.support) (fun x => ?_) fun x => ?_
  · refine (norm_sub_le _ _).trans ?_
    linarith [Lines.norm_entry_le (fderiv ℝ φ x) 0 1, Lines.norm_entry_le (fderiv ℝ φ x) 1 0, h1 x]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [ckTest_nonneg h]) fun w => ?_
    rw [fderiv_curl h0]
    refine (norm_sub_le _ _).trans ?_
    linarith [Lines.norm_entry_le (fderiv ℝ (fderiv ℝ φ) x w) 0 1,
      Lines.norm_entry_le (fderiv ℝ (fderiv ℝ φ) x w) 1 0, snd_le h x w]

lemma ckTest_hBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {ψ : Plane → F}
    (h : IsCkTest n 1 U B ψ) (hn : 1 ≤ n) (y : Plane) : Lines.HBound y 2 (2 * B) ψ := by
  obtain ⟨h1, h2⟩ := ckTest_bounds h hn
  have := Lines.HBound.of_fderiv (z := y) one_pos (ckTest_nonneg h)
    (h.contDiff.differentiable (by exact_mod_cast (by omega : n ≠ 0))) h1 (by simpa using h2)
  rwa [mul_one] at this

end Tests

lemma abs_setIntegral_le {y : Plane} {f : Plane → ℝ} {A : ℝ}
    (h : ∀ x ∈ openSquare y 2, |f x| ≤ A) : |∫ x in openSquare y 2, f x| ≤ 4 * A := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (Spaces.volume_openSquare_ne_top y 2).lt_top
    fun x hx => (Real.norm_eq_abs (f x)).trans_le (h x hx)
  rwa [measureReal_def, Norms.volume_openSquare y (by norm_num), ENNReal.toReal_ofReal
    (by norm_num), mul_comm, Real.norm_eq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at this

/-! ### Products with a divergence -/

/-- `∫ w (∇·E) ψ` for a small field `E`, §11.3. -/
theorem exists_product_le : ∃ C : ℝ, 0 < C ∧ ∀ (y : Plane) (E p : Plane → Plane)
    (w ψ : Plane → ℝ) (A S B : ℝ), ContDiff ℝ 1 E → Lines.HBound y 2 A E → 0 ≤ A → 0 ≤ S →
    IsH1 (openSquare y 2) w p → (∀ x ∈ openSquare y 2, |w x| ≤ S) →
    negNorm (1 / 10) y 2 p ≤ ENNReal.ofReal S → IsCkTest 1 1 (openSquare y 2) B ψ →
    |∫ x in openSquare y 2, w x * divergence E x * ψ x| ≤ C * A * S * B := by
  obtain ⟨C, hC, h1⟩ := Lines.exists_pairing_le
  refine ⟨16 * C + 4, by positivity, fun y E p w ψ A S B hE hEA hA hS hw hwS hp hψ => ?_⟩
  have hO := isOpen_openSquare y 2
  have hb := isBounded_openSquare y 2
  have hB := ckTest_nonneg hψ
  have hψ1 : ContDiff ℝ 1 ψ := by exact_mod_cast hψ.contDiff
  have h10 := isH10_mul hO hw hψ1 hψ.compact hψ.support
  have h2 := integral_inner_grad hO hb hE h10
  have mE := memLp_of_continuous hO hb hE.continuous 2
  have mψE := memLp_of_continuous hO hb (hψ1.continuous.smul hE.continuous) 2
    (f := fun x => ψ x • E x)
  have i1 : Integrable (fun x => ⟪p x, ψ x • E x⟫) (volume.restrict (openSquare y 2)) :=
    integrable_inner hw.gradMemLp mψE
  have i2 : Integrable (fun x => w x * ⟪E x, ∇ ψ x⟫) (volume.restrict (openSquare y 2)) :=
    integrable_mul hw.memLp (memLp_of_continuous hO hb
      (hE.continuous.inner (Basic.continuous_gradient hψ1)) 2)
  have e1 : ∫ x in openSquare y 2, w x * divergence E x * ψ x =
      -(∫ x in openSquare y 2, w x * ⟪E x, ∇ ψ x⟫) -
        ∫ x in openSquare y 2, ⟪p x, ψ x • E x⟫ := by
    have e2 : ∀ x, ⟪E x, w x • ∇ ψ x + ψ x • p x⟫ =
        w x * ⟪E x, ∇ ψ x⟫ + ⟪p x, ψ x • E x⟫ := fun x => by
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        real_inner_comm (p x)]
    simp only [e2] at h2
    rw [integral_add i2 i1] at h2
    have e3 : ∫ x in openSquare y 2, w x * divergence E x * ψ x =
        ∫ x in openSquare y 2, divergence E x * (w x * ψ x) :=
      integral_congr_ae (.of_forall fun x => by simp only; ring)
    rw [e3]
    linarith
  have b1 : |∫ x in openSquare y 2, w x * ⟪E x, ∇ ψ x⟫| ≤ 4 * (S * (A * B)) := by
    refine abs_setIntegral_le fun x hx => ?_
    rw [abs_mul]
    refine mul_le_mul (hwS x hx) ?_ (abs_nonneg _) hS
    refine (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hEA.1 x hx) ?_ (norm_nonneg _) hA)
    rw [Basic.norm_gradient_eq]
    exact (ckTest_bounds hψ le_rfl).2 x
  have b2 := h1 y 2 (2 * (2 * B * A)) (2 * S) (by norm_num) (by positivity) (by positivity) p _
    ((ckTest_hBound hψ le_rfl y).smul (by positivity) hA (by norm_num) hEA) (by
      rw [ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul_right hp _)
  rw [e1, abs_sub_comm, sub_neg_eq_add]
  refine (abs_add_le _ _).trans ((add_le_add b2 b1).trans (le_of_eq ?_))
  ring

/-- Two of the terms of Lemma 11.5 (ii), for a gauge at the length one. -/
theorem exists_products_le : ∃ C : ℝ, 0 < C ∧ ∀ (η : ℝ) (d : Plane → Plane) (ρ k : Plane → ℝ)
    (e : Plane → Plane) (y : Plane) (p : Plane → Plane) (w ψ : Plane → ℝ) (A S B : ℝ),
    UnitGauge 1 η d ρ k e → Lines.HBound y 2 A e → 0 ≤ A → 0 ≤ S →
    IsH1 (openSquare y 2) w p → (∀ x ∈ openSquare y 2, |w x| ≤ S) →
    negNorm (1 / 10) y 2 p ≤ ENNReal.ofReal S → IsCkTest 1 1 (openSquare y 2) B ψ →
    |∫ x, w x * (ρ x - 1) * ψ x| ≤ C * A * S * B ∧ |∫ x, w x * k x * ψ x| ≤ C * A * S * B := by
  obtain ⟨C, hC, h⟩ := exists_product_le
  refine ⟨C, hC, fun η d ρ k e y p w ψ A S B G he hA hS hw hwS hp hψ => ?_⟩
  have off : ∀ x ∉ openSquare y 2, ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hψ.support h)
  have hrot : Lines.HBound y 2 A fun x => rot (e x) := by
    refine ⟨fun x hx => by rw [norm_rot]; exact he.1 x hx, fun x hx x' hx' => ?_⟩
    rw [← rot_sub, norm_rot]
    exact he.2 x hx x' hx'
  constructor
  · rw [integral_eq_restrict fun x hx => by rw [off x hx, mul_zero]]
    refine (le_of_eq ?_).trans (h y e p w ψ A S B G.contDiff he hA hS hw hwS hp hψ)
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    have := G.div_eq x
    rw [one_pow, one_mul] at this
    simp only [this]
  · rw [integral_eq_restrict fun x hx => by rw [off x hx, mul_zero], ← abs_neg, ← integral_neg]
    refine (le_of_eq ?_).trans (h y _ p w ψ A S B (contDiff_rot G.contDiff) hrot hA hS hw hwS hp hψ)
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    have := G.curl_eq x
    rw [one_pow, one_mul] at this
    simp only [divergence_rot (G.contDiff.differentiable one_ne_zero x), this]
    ring

/-! ### The targets -/

lemma isH1_sub_one {y : Plane} {l : ℝ} {χ : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 (openSquare y l) χ p) : IsH1 (openSquare y l) (fun u => χ u - 1) p := by
  have := finite_of_bounded (isBounded_openSquare y l)
  exact (h.sub (IsH1.const (1 : ℝ))).congr_ae (.of_forall fun x => by simp)
    (.of_forall fun x => by simp)

lemma square_two_subset (y : Plane) : openSquare y 2 ⊆ openSquare y 3 :=
  Hoelder.openSquare_mono y (by norm_num)

theorem _root_.PlanarDrift.Residual.QuotientProducts.proof_of (hA : Gauge.Affine.Stmt)
    (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) (hV : Gauge.Divergence.Stmt)
    (hC : Gauge.Current.Stmt) (hM : Residual.Matched.Stmt) : Residual.QuotientProducts.Stmt := by
  have H : Gauges := ⟨hA, hD, hR, hV, hC⟩
  obtain ⟨δ₁, C₁, hδ₁, hC₁, h1⟩ := hM
  obtain ⟨C, hC, h2⟩ := exists_products_le
  refine ⟨δ₁, C * 2 * C₁, hδ₁, by positivity,
    fun μ Q η P N δ s r X b d h hδ y M hy hM0 hM ψ B hψ => ?_⟩
  obtain ⟨p, hp⟩ := exists_gradient H h
  obtain ⟨k1, k2, -⟩ := h1 μ Q η P N δ s r X b d h hδ y p M hy (hp y 3) hM0 hM
  obtain ⟨hs, hr⟩ := setting_pos h
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h.three_le
  have hδ0 := h.delta_pos.le
  have hW : 0 ≤ M + (1 - (s / r) ^ 2) * δ :=
    add_nonneg hM0 (mul_nonneg (by linarith [(theta_mem h).2]) hδ0)
  have hres := (residual_bounds h.completion.good hs h.three_le hδ0).2 y 2 (by norm_num)
    (by linarith) ((square_two_subset y).trans hy)
  have key := h2 _ _ _ _ _ y p _ ψ (2 * δ) (C₁ * (M + (1 - (s / r) ^ 2) * δ)) B
    (H.unit_self h.eta_pos hs d X) hres (by positivity) (by positivity)
    (isH1_sub_one (hp y 2)) k1 k2 hψ
  have e : C * (2 * δ) * (C₁ * (M + (1 - (s / r) ^ 2) * δ)) * B =
      C * 2 * C₁ * δ * (M + (1 - (s / r) ^ 2) * δ) * B := by ring
  rwa [e] at key

/-- The sum of the bounds of the five terms. -/
lemma five_terms {C C' C₁ δ W B D σ i₁ i₂ i₃ i₄ i₅ : ℝ} (hC : 0 ≤ C)
    (hC₁ : 0 ≤ C₁) (hW : 0 ≤ W) (hB : 0 ≤ B) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2)
    (h₁ : |i₁| ≤ 4 * (C₁ * W * (δ * B))) (h₂ : |i₂| ≤ C' * 2 * (2 * B) * (2 * (C₁ * δ * W)))
    (h₃ : |i₃| ≤ C' * 2 * (2 * B) * (2 * (C₁ * W))) (h₄ : |i₄| ≤ C * (2 * δ) * (C₁ * W) * (2 * B))
    (h₅ : |i₅| ≤ C * (2 * δ) * (C₁ * W) * (2 * B)) :
    |i₁ + 1 * i₂ + D * i₃ + σ * i₄ + 1 * i₅| ≤
      C₁ * (4 + 8 * C' + 12 * C) * (δ + |D|) * W * B := by
  have hD := abs_nonneg D
  have a3 : |D * i₃| ≤ |D| * (C' * 2 * (2 * B) * (2 * (C₁ * W))) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h₃ hD
  have a4 : |σ * i₄| ≤ 2 * (C * (2 * δ) * (C₁ * W) * (2 * B)) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith [hσ.1], hσ.2⟩) h₄ (abs_nonneg _) (by norm_num)
  have a5 := abs_add_le (i₁ + 1 * i₂ + D * i₃ + σ * i₄) (1 * i₅)
  have a6 := abs_add_le (i₁ + 1 * i₂ + D * i₃) (σ * i₄)
  have a7 := abs_add_le (i₁ + 1 * i₂) (D * i₃)
  have a8 := abs_add_le i₁ (1 * i₂)
  rw [one_mul] at a5 a8
  have p1 : 0 ≤ C₁ * W * B * |D| := by positivity
  have p2 : 0 ≤ C₁ * W * B * |D| * C := by positivity
  simp only [one_mul] at a5 a6 a7 a8 ⊢
  have e : C₁ * (4 + 8 * C' + 12 * C) * (δ + |D|) * W * B =
      4 * (C₁ * W * (δ * B)) + C' * 2 * (2 * B) * (2 * (C₁ * δ * W)) +
      |D| * (C' * 2 * (2 * B) * (2 * (C₁ * W))) + 2 * (C * (2 * δ) * (C₁ * W) * (2 * B)) +
      C * (2 * δ) * (C₁ * W) * (2 * B) + 4 * (C₁ * W * B * |D|) +
      12 * (C₁ * W * B * |D| * C) := by ring
  rw [e]
  linarith

theorem _root_.PlanarDrift.Residual.QuotientField.proof_of (hA : Gauge.Affine.Stmt)
    (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) (hV : Gauge.Divergence.Stmt)
    (hC : Gauge.Current.Stmt) (hM : Residual.Matched.Stmt) : Residual.QuotientField.Stmt := by
  have H : Gauges := ⟨hA, hD, hR, hV, hC⟩
  obtain ⟨δ₁, C₁, hδ₁, hC₁, h1⟩ := hM
  obtain ⟨C, hC, h2⟩ := exists_products_le
  obtain ⟨C', hC', h3⟩ := Lines.exists_pairing_le
  refine ⟨δ₁, C₁ * (4 + 8 * C' + 12 * C), hδ₁, by positivity,
    fun μ Q η P N δ s r X b d h hδ y p M hy hp hM0 hM σ hσ φ B hφ => ?_⟩
  obtain ⟨k1, k2, k3⟩ := h1 μ Q η P N δ s r X b d h hδ y p M hy hp hM0 hM
  obtain ⟨hs, hr⟩ := setting_pos h
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h.three_le
  have hδ0 := h.delta_pos.le
  have hres := (residual_bounds h.completion.good hs h.three_le hδ0).2 y 2 (by norm_num)
    (by linarith) ((square_two_subset y).trans hy)
  have hres1 := (residual_bounds h.completion.good hs h.three_le hδ0).1
  have G' := H.unit_self h.eta_pos hs d X
  have cχ := continuous_quotient H h
  have hB := ckTest_nonneg hφ
  have hO := isOpen_openSquare y 2
  have hb := isBounded_openSquare y 2
  have hp2 : IsH1 (openSquare y 2) (densityQuotient η b d r s X) p :=
    Bg.H1Restrict.proof _ _ hO (square_two_subset y) _ _ hp
  set W := M + (1 - (s / r) ^ 2) * δ with hWdef
  have hW : 0 ≤ W := add_nonneg hM0 (mul_nonneg (by linarith [(theta_mem h).2]) hδ0)
  set a := runningDiffusivity μ η s with ha
  set ρ := rescale X s (density η d s)
  set k := rescale X s (stream η d s)
  set e := rescale X s (s • residual η d s)
  set χ := densityQuotient η b d r s X
  have t1 := (h2 _ _ _ _ _ y p _ (divergence φ) (2 * δ) (C₁ * W) (2 * B) G' hres (by positivity)
    (by positivity) (isH1_sub_one hp2) k1 k2 (ckTest_divergence hφ)).1
  have t2 := (h2 _ _ _ _ _ y p _ (curl φ) (2 * δ) (C₁ * W) (2 * B) G' hres (by positivity)
    (by positivity) (isH1_sub_one hp2) k1 k2 (ckTest_curl hφ)).2
  have hφH := ckTest_hBound hφ (by norm_num) y
  have t3 := h3 y 2 (2 * B) (2 * (C₁ * δ * W)) (by norm_num) (by positivity) (by positivity)
    (fun u => flux ρ (-k) p u - a • p u) φ hφH (by
      rw [ENNReal.ofReal_mul (by norm_num)]; exact mul_le_mul_right k3 _)
  have t4 := h3 y 2 (2 * B) (2 * (C₁ * W)) (by norm_num) (by positivity) (by positivity)
    p φ hφH (by rw [ENNReal.ofReal_mul (by norm_num)]; exact mul_le_mul_right k2 _)
  have off : ∀ x ∉ openSquare y 2, x ∉ tsupport φ := fun x hx h => hx (hφ.support h)
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast hφ.contDiff
  have hφ1 : ContDiff ℝ 1 φ := hφ2.of_le (by norm_num)
  have t5 : |∫ x in openSquare y 2, (χ x - 1) * ⟪e x, φ x⟫| ≤ 4 * (C₁ * W * (δ * B)) := by
    refine abs_setIntegral_le fun x hx => ?_
    rw [abs_mul]
    refine mul_le_mul (k1 x hx) ((abs_real_inner_le_norm _ _).trans (mul_le_mul
      (hres1 x (hy (square_two_subset y hx))) ((ckTest_bounds hφ (by norm_num)).1 x)
      (norm_nonneg _) hδ0)) (abs_nonneg _) (by positivity)
  rw [integral_eq_restrict fun x hx => by rw [div_zero_off (off x hx), mul_zero]] at t1
  rw [integral_eq_restrict fun x hx => by rw [curl_zero_off (off x hx), mul_zero]] at t2
  have mφ := memLp_of_continuous hO hb hφ1.continuous 2
  have mflux : MemLp (flux ρ (-k) p) 2 (volume.restrict (openSquare y 2)) :=
    (G'.isCoeff _).neg.memLp_flux hp2.gradMemLp
  have cw : Continuous fun x => χ x - 1 := cχ.sub continuous_const
  have ci : ∀ {f : Plane → ℝ}, Continuous f → Integrable f (volume.restrict (openSquare y 2)) :=
    fun hf => memLp_one_iff_integrable.1 (memLp_of_continuous hO hb hf 1)
  have i1 : Integrable (fun x => (χ x - 1) * ⟪e x, φ x⟫) (volume.restrict (openSquare y 2)) :=
    ci (cw.mul (G'.contDiff.continuous.inner hφ1.continuous))
  have i2 : Integrable (fun x => ⟪flux ρ (-k) p x - a • p x, φ x⟫)
      (volume.restrict (openSquare y 2)) :=
    integrable_inner (mflux.sub (hp2.gradMemLp.const_smul a)) mφ
  have i3 : Integrable (fun x => ⟪p x, φ x⟫) (volume.restrict (openSquare y 2)) :=
    integrable_inner hp2.gradMemLp mφ
  have i4 : Integrable (fun x => (χ x - 1) * (ρ x - 1) * divergence φ x)
      (volume.restrict (openSquare y 2)) :=
    ci ((cw.mul (G'.cont_rho.sub continuous_const)).mul (continuous_divergence hφ1))
  have i5 : Integrable (fun x => (χ x - 1) * k x * curl φ x) (volume.restrict (openSquare y 2)) :=
    ci ((cw.mul G'.cont_k).mul (continuous_curl hφ1))
  have i6 : Integrable (fun x => (χ x - 1) * ⟪e x, φ x⟫ +
      1 * ⟪flux ρ (-k) p x - a • p x, φ x⟫ + (a - σ) * ⟪p x, φ x⟫)
      (volume.restrict (openSquare y 2)) := (i1.add (i2.const_mul 1)).add (i3.const_mul (a - σ))
  have eq : identityPair ρ k e σ χ p φ = (∫ x in openSquare y 2, (χ x - 1) * ⟪e x, φ x⟫) +
      (1 * ∫ x in openSquare y 2, ⟪flux ρ (-k) p x - a • p x, φ x⟫) +
      ((a - σ) * ∫ x in openSquare y 2, ⟪p x, φ x⟫) +
      (σ * ∫ x in openSquare y 2, (χ x - 1) * (ρ x - 1) * divergence φ x) +
      1 * ∫ x in openSquare y 2, (χ x - 1) * k x * curl φ x := by
    rw [← integral_lin i1 i2 i3, ← integral_lin i6 i4 i5, identityPair,
      integral_eq_restrict (V := openSquare y 2) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (off x hx), div_zero_off (off x hx),
          curl_zero_off (off x hx)]; simp]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [inner_sub_left, inner_smul_left, conj_trivial]
    ring
  rw [eq]
  exact five_terms hC.le hC₁.le hW hB hσ t5 t3 t4 t1 t2

end PlanarDrift.Comparison
