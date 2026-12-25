module

public import PlanarDrift.Proofs.Residual.Comparison.Alpha
public import PlanarDrift.Proofs.Residual.Comparison.Partition
import PlanarDrift.Proofs.Bg.Basic.Gradient
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Targets `Residual.ComparisonField` and `Residual.ComparisonSize`: Lemma 11.6 (i) and (ii),
§11.3, proofs §11.3. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.LeadingB (resolventOp_eq_zero)

namespace PlanarDrift.Comparison

open Spaces

lemma average_nonneg {η r s D : ℝ} {b : Plane → Plane} {N : ℕ} {X : Plane}
    (h : IsAverageBound η b r N s X D) : 0 ≤ D :=
  (abs_nonneg _).trans (h.average 0 (by simp) (0 : Plane → ℝ)
    ⟨contDiff_const, by simp [tsupport], fun j _ y => by simp⟩)

theorem _root_.PlanarDrift.Residual.ComparisonField.proof_of (hA : Gauge.Affine.Stmt)
    (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) (hV : Gauge.Divergence.Stmt)
    (hC : Gauge.Current.Stmt) (hF : Residual.Flux.Stmt) (hI : Residual.Identity.Stmt)
    (hQ : Residual.QuotientField.Stmt) (hα : Residual.Alpha.Stmt) :
    Residual.ComparisonField.Stmt := by
  obtain ⟨δ₁, C, hδ₁, hC, h1⟩ := exists_compare ⟨hA, hD, hR, hV, hC⟩ hF hI hQ
  obtain ⟨δ₂, C₂, hδ₂, hC₂, h2⟩ := hα
  refine ⟨min δ₁ δ₂, 2 * C * (C₂ + 1), by positivity, by positivity,
    fun μ Q η P N δ s r X b d D hs' hδ σ hσ hσδ φ hφ => ?_⟩
  have h := hs'.toQuotientSetting
  have hD0 := average_nonneg hs'.average
  have hδ0 := h.delta_pos.le
  obtain ⟨hθ0, hθ1⟩ := theta_mem h
  have hN := hs'.large
  have ht := ckTest_of_testAt hφ (by norm_num) (n := 2) (by norm_num)
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at ht
  refine (h1 μ Q η P N δ s r X b d h (hδ.trans (min_le_left _ _)) (by omega) (C₂ * (D + δ))
    (by positivity) (h2 μ Q η P N δ s r X b d D hs' (hδ.trans (min_le_right _ _))) σ hσ φ 1
    ht).trans ?_
  have e1 : (1 - (s / r) ^ 2) * δ ≤ D + δ := by nlinarith
  calc _ ≤ C * (2 * δ) * ((C₂ + 1) * (D + δ)) * 1 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (by linarith) ?_ (by positivity))
          zero_le_one
        · exact mul_le_mul_of_nonneg_left (by linarith) hC.le
        · have := mul_nonneg (by linarith : 0 ≤ 1 - (s / r) ^ 2) hδ0
          positivity
    _ = _ := by ring

/-! ### The size -/

/-- The operator `𝓑` on a test field. -/
lemma norm_resolventOp_le {U : Set Plane} {φ : Plane → Plane} {B σ : ℝ} (h : IsCkTest 2 1 U B φ)
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (x : Plane) : ‖resolventOp σ φ x‖ ≤ 7 * B := by
  rw [resolventOp_eq (by exact_mod_cast h.contDiff) σ x]
  have a1 := (ckTest_bounds h (by norm_num)).1 x
  have a2 := (ckTest_bounds (ckTest_divergence h) le_rfl).2 x
  have a3 := (ckTest_bounds (ckTest_curl h) le_rfl).2 x
  rw [← Basic.norm_gradient_eq] at a2 a3
  have a4 : ‖σ • ∇ (divergence φ) x‖ ≤ 2 * (2 * B) := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hσ.1])]
    exact mul_le_mul hσ.2 a2 (norm_nonneg _) (by norm_num)
  have b1 := norm_sub_le (φ x - σ • ∇ (divergence φ) x) (rot (∇ (curl φ) x))
  have b2 := norm_sub_le (φ x) (σ • ∇ (divergence φ) x)
  rw [norm_rot] at b1
  linarith

lemma abs_integral_resolvent_le {e φ : Plane → Plane} {δ B σ : ℝ}
    (he : ∀ u ∈ openSquare 0 4, ‖e u‖ ≤ δ) (h : IsCkTest 2 1 (openSquare 0 4) B φ)
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) : |∫ y, ⟪e y, resolventOp σ φ y⟫| ≤ 112 * δ * B := by
  have hφ : ContDiff ℝ 2 φ := by exact_mod_cast h.contDiff
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (he 0 fun i => by simp)
  rw [integral_eq_restrict (V := openSquare 0 4) fun x hx => by
    rw [resolventOp_eq_zero hφ σ fun h' => hx (h.support h'), inner_zero_right]]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := δ * (7 * B))
    (f := fun y => ⟪e y, resolventOp σ φ y⟫)
    (Spaces.volume_openSquare_ne_top (0 : Plane) 4).lt_top
    fun x hx => (norm_inner_le_norm (𝕜 := ℝ) (e x) (resolventOp σ φ x)).trans
      (mul_le_mul (he x hx) (norm_resolventOp_le h hσ x) (norm_nonneg _) hδ)
  rw [measureReal_def, Norms.volume_openSquare _ (by norm_num), ENNReal.toReal_ofReal
    (by norm_num), Real.norm_eq_abs] at h1
  linarith

lemma testAt_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {l τ : ℝ} {x : Plane}
    {φ : Plane → F} (hτ : 0 < τ) (h : IsTestAt (l * τ) x φ) :
    IsTestAt l 0 fun u => φ (x + τ • u) := by
  have hc : Continuous fun u : Plane => x + τ • u := by fun_prop
  refine ⟨h.contDiff.comp (contDiff_const.add (contDiff_id.const_smul τ)), fun u hu => ?_,
    fun j hj u => ?_⟩
  · have h1 : tsupport (fun u => φ (x + τ • u)) ⊆ (fun u => x + τ • u) ⁻¹' tsupport φ :=
      closure_minimal (fun u hu => subset_tsupport φ hu) ((isClosed_tsupport φ).preimage hc)
    have h2 := h.support (h1 hu)
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.le,
      mul_comm] at h2
    rw [mem_ball_zero_iff]
    exact lt_of_mul_lt_mul_right h2 hτ.le
  · have h1 : ContDiff ℝ j fun u => φ (x + u) :=
      (h.contDiff.comp (contDiff_const.add contDiff_id)).of_le (by exact_mod_cast le_top)
    have h2 := congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) τ h1) u
    have h3 := h.bound j hj (x + τ • u)
    rw [h2, norm_smul, iteratedFDeriv_comp_add_left, Real.norm_of_nonneg (by positivity)]
    rwa [mul_pow, mul_assoc] at h3

lemma divergence_scale {τ : ℝ} {x : Plane} {φ : Plane → Plane} (h : Differentiable ℝ φ)
    (u : Plane) : divergence (fun u => φ (x + τ • u)) u = τ * divergence φ (x + τ • u) := by
  have h1 : HasFDerivAt (fun u : Plane => x + τ • u) (τ • ContinuousLinearMap.id ℝ Plane) u :=
    ((hasFDerivAt_id u).const_smul τ).const_add x
  have h2 := ((h (x + τ • u)).hasFDerivAt.comp u h1).fderiv
  have h3 : fderiv ℝ (fun u => φ (x + τ • u)) u = _ := h2
  simp only [divergence, h3]
  simp [mul_add]

/-- The change of variables of §11.3. -/
lemma rhsPair_scale (η r σ : ℝ) {τ : ℝ} (hτ : 0 < τ) (b : Plane → Plane) (x : Plane)
    {φ : Plane → Plane} (h : Differentiable ℝ φ) :
    rhsPair η b r σ 0 r φ = τ * rhsPair η b r σ (r • x) (τ * r) fun u => φ (x + τ • u) := by
  set F : Plane → ℝ := fun y => ⟪(r * η * density η b r (0 + r • y)) • b (0 + r • y), φ y⟫ +
    (σ - 1) * density η b r (0 + r • y) * divergence φ y with hF
  have e0 : rhsPair η b r σ 0 r φ = ∫ y, F y := rfl
  have e1 : ∫ y, F y = τ ^ 2 * ∫ u, F (x + τ • u) := by
    have h1 := Measure.integral_comp_smul (volume : Measure Plane) (fun u => F (x + u)) τ
    rw [finrank_euclideanSpace_fin, integral_add_left_eq_self F x,
      abs_of_pos (by positivity), smul_eq_mul] at h1
    rw [h1, mul_inv_cancel_left₀ (by positivity)]
  rw [e0, e1, pow_two, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have e2 : (0 : Plane) + r • (x + τ • u) = r • x + (τ * r) • u := by module
  simp only [hF, e2, rescale, divergence_scale h, inner_smul_left, conj_trivial]
  ring

theorem _root_.PlanarDrift.Residual.ComparisonSize.proof_of
    (hF : Residual.ComparisonField.Stmt) : Residual.ComparisonSize.Stmt := by
  obtain ⟨δ₀, C, hδ₀, hC, h1⟩ := hF
  refine ⟨δ₀, C + 112, hδ₀, by positivity,
    fun μ Q η P N δ τ r x b d D hs' hδ σ hσ hσδ φ hφ => ?_⟩
  have h := hs'.toQuotientSetting
  obtain ⟨hs, hr⟩ := setting_pos h
  have hτ : 0 < τ := pos_of_mul_pos_left hs hr.le
  have hD0 := average_nonneg hs'.average
  have hδ0 := h.delta_pos.le
  have hN : (24 : ℝ) ≤ N := by exact_mod_cast hs'.large
  have hφ' := testAt_scale hτ hφ
  have k1 := h1 μ Q η P N δ (τ * r) r (r • x) b d D hs' hδ σ hσ hσδ _ hφ'
  have ht := ckTest_of_testAt hφ' (by norm_num) (n := 2) (by norm_num)
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at ht
  have k2 := abs_integral_resolvent_le (fun u hu =>
    (residual_bounds h.completion.good hs h.three_le hδ0).1 u
      (Hoelder.openSquare_mono 0 (by linarith) hu)) ht hσ
  rw [rhsPair_scale η r σ hτ b x (hφ.contDiff.differentiable (by simp)), abs_mul,
    abs_of_pos hτ]
  have k3 := abs_sub_abs_le_abs_sub (rhsPair η b r σ (r • x) (τ * r) fun u => φ (x + τ • u))
    (∫ y, ⟪rescale (r • x) (τ * r) ((τ * r) • residual η d (τ * r)) y,
      resolventOp σ (fun u => φ (x + τ • u)) y⟫)
  have k4 : C * δ * (D + δ) ≤ C * δ * (1 + D) :=
    mul_le_mul_of_nonneg_left (by linarith [h.delta_le]) (by positivity)
  have k5 : 0 ≤ 112 * δ * D := by positivity
  calc _ ≤ τ * ((C + 112) * δ * (1 + D)) := mul_le_mul_of_nonneg_left (by linarith) hτ.le
    _ = _ := by ring

end PlanarDrift.Comparison
