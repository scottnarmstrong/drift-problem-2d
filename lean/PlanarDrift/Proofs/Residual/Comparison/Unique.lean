module

public import PlanarDrift.Proofs.Residual.Comparison.Alpha
public import PlanarDrift.Proofs.Residual.Comparison.Partition

/-! Target `Residual.Unique`: (11.9), §11.4. The iteration of `Residual.Alpha` for
`r = s`, where one step decreases the supremum by a factor `1 - c`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Comparison

open Spaces

/-- The numbers: `N ≥ C₁ (1 + L)` with `L = P log g⁻¹`. -/
lemma unique_numbers {c K : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 2) (hK : 0 < K) :
    ∃ C₁ : ℝ, 24 ≤ C₁ ∧ ∀ (N : ℕ) (L : ℝ), 0 ≤ L → C₁ * (1 + L) ≤ N →
      K * ((1 - c) ^ (N / 8) * (1 + N * Real.exp (2 * L))) ≤ Real.exp (-(2 * L)) := by
  set A := K * Real.exp c * (16 / c) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨24 + 16 / c * (4 + |Real.log A|), by
    have : 0 ≤ 16 / c * (4 + |Real.log A|) := by positivity
    linarith, fun N L hL hN => ?_⟩
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h1 : (1 - c) ^ (N / 8) ≤ Real.exp c * Real.exp (-(c * N / 8)) := by
    calc (1 - c) ^ (N / 8) ≤ Real.exp (-c) ^ (N / 8) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c)]) _
      _ = Real.exp (((N / 8 : ℕ) : ℝ) * -c) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (c + -(c * N / 8)) := Real.exp_le_exp.2 (by nlinarith [(nat_div_bounds N).1])
      _ = _ := Real.exp_add _ _
  have h2 : 1 + (N : ℝ) ≤ 16 / c * Real.exp (c * N / 16) := by
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c * N / 16))
      (by positivity : 0 ≤ 16 / c)
    have h4 : 16 / c * (c * N / 16 + 1) = N + 16 / c := by field_simp
    have h5 : 1 ≤ 16 / c := (one_le_div hc).2 (by linarith)
    linarith
  have h3 : 1 + N * Real.exp (2 * L) ≤ 16 / c * Real.exp (c * N / 16) * Real.exp (2 * L) := by
    have h4 : 1 ≤ Real.exp (2 * L) := Real.one_le_exp (by positivity)
    have h5 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (2 * L)).le
    linarith
  have h4 : c * N / 16 ≥ 4 * L + Real.log A := by
    have h5 : 16 / c * (4 + |Real.log A|) * (1 + L) ≤ N := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ c / 16)
    have h7 : c / 16 * (16 / c * (4 + |Real.log A|) * (1 + L)) =
        (4 + |Real.log A|) * (1 + L) := by field_simp
    rw [h7] at h6
    have h8 := mul_nonneg (abs_nonneg (Real.log A)) hL
    linarith [le_abs_self (Real.log A)]
  calc _ ≤ K * (Real.exp c * Real.exp (-(c * N / 8)) *
        (16 / c * Real.exp (c * N / 16) * Real.exp (2 * L))) := by
        have : 0 ≤ 1 + (N : ℝ) * Real.exp (2 * L) := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h3 this (by positivity)) hK.le
    _ = A * Real.exp (-(c * N / 8) + c * N / 16 + 2 * L) := by
        rw [Real.exp_add, Real.exp_add, hA]; ring
    _ = Real.exp (Real.log A + (-(c * N / 8) + c * N / 16 + 2 * L)) := by
        rw [Real.exp_add (Real.log A), Real.exp_log hA0]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- One step for `θ = 1`. -/
lemma unique_step {y : Plane} {f Φ : Plane → ℝ} {a c ε : ℝ} (hΦ0 : ∀ u, 0 ≤ Φ u)
    (hΦ : Continuous Φ) (hc : HasCompactSupport Φ) (ha : 0 ≤ a)
    (hf : ∀ u ∈ tsupport Φ, |f u| ≤ a) (hΦ1 : ∫ u, Φ u ≤ 1 - 2 * c)
    (h : |f y - ∫ u, f u * Φ u| ≤ ε * a) (hε : ε ≤ c) : |f y| ≤ (1 - c) * a + 0 := by
  have iΦ : Integrable Φ := hΦ.integrable_of_hasCompactSupport hc
  have h1 : |∫ u, f u * Φ u| ≤ a * ∫ u, Φ u := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (.of_forall fun _ => abs_nonneg _) (iΦ.const_mul a) (.of_forall fun u => ?_))
    simp only
    rw [abs_mul, abs_of_nonneg (hΦ0 u)]
    by_cases hu : u ∈ tsupport Φ
    · exact mul_le_mul_of_nonneg_right (hf u hu) (hΦ0 u)
    · rw [image_eq_zero_of_notMem_tsupport hu, mul_zero, mul_zero]
  have h2 := mul_le_mul_of_nonneg_left hΦ1 ha
  have h3 := mul_le_mul_of_nonneg_right hε ha
  have h4 := abs_add_le (f y - ∫ u, f u * Φ u) (∫ u, f u * Φ u)
  rw [sub_add_cancel] at h4
  linarith

/-- The supremum of `χ - 1` for two good drifts, §11.4. -/
theorem exists_unique_sup (H : Gauges) (hM : Residual.Matched.Stmt)
    (hQ : Residual.QuotientMean.Stmt) (K : ℝ) (hK : 0 < K) : ∃ δ₁ C₁ : ℝ, 0 < δ₁ ∧ 24 ≤ C₁ ∧
    ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s : ℝ) (X : Plane) (b d : Drift),
      QuotientSetting μ Q η P N δ s s X b d → IsGoodHalo μ Q η P N δ s X b → δ ≤ δ₁ →
      0 < coupling η Q s → coupling η Q s ≤ 1 → 0 ≤ P →
      C₁ * (1 + P * Real.log (coupling η Q s)⁻¹) ≤ N → ∃ M : ℝ, 0 ≤ M ∧
        K * M ≤ coupling η Q s ^ (2 * P) ∧
        ∀ u ∈ openSquare 0 8, |densityQuotient η b d s s X u - 1| ≤ M := by
  obtain ⟨δm, Cm, hδm, hCm, hm⟩ := hM
  obtain ⟨δ₁, C₁, c₀, hδ₁, hC₁, hc₀, h1⟩ := hQ
  set c := min c₀ (1 / 2) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨C₂, hC₂, h2⟩ := unique_numbers hc0 (min_le_right _ _) (by positivity : 0 < K * Cm)
  refine ⟨min (min δm δ₁) (c / C₁), C₂, by positivity, hC₂,
    fun μ Q η P N δ s X b d h hb hδ hg hg1 hP hN => ?_⟩
  simp only [le_min_iff] at hδ
  obtain ⟨⟨hδm', hδ₁'⟩, hδc⟩ := hδ
  have hsm : C₁ * δ ≤ c := by rwa [le_div_iff₀ hC₁, mul_comm] at hδc
  obtain ⟨hs, -⟩ := setting_pos h
  have hθ : (s / s) ^ 2 = 1 := by rw [div_self hs.ne', one_pow]
  set g := coupling η Q s with hgdef
  set L := P * Real.log g⁻¹ with hL
  have hL0 : 0 ≤ L := mul_nonneg hP (Real.log_nonneg ((one_le_inv₀ hg).2 hg1))
  have hN24 : (24 : ℝ) ≤ N := by nlinarith
  have e1 : g ^ (-P) = Real.exp L := by
    rw [Real.rpow_def_of_pos hg, hL, Real.log_inv]; congr 1; ring
  have e2 : g ^ (2 * P) = Real.exp (-(2 * L)) := by
    rw [Real.rpow_def_of_pos hg, hL, Real.log_inv]; congr 1; ring
  have m1 := (moments_le hb).1
  have m2 := (moments_le h.completion.good).2
  rw [← hgdef, e1] at m1 m2
  have cχ := (continuous_quotient H h).sub (continuous_const (y := (1 : ℝ)))
  have crude := crude_sup (fun μ Q η P N δ s r X b d h hδ y p M a1 a2 a3 a4 =>
    (hm μ Q η P N δ s r X b d h hδ y p M a1 a2 a3 a4).1) H h hδm' (Real.exp_pos _).le
    (Real.exp_pos _).le m1 m2
  rw [hθ, sub_self, zero_mul, add_zero, ← Real.exp_add, ← two_mul] at crude
  have hc1 : c ≤ 1 / 2 := min_le_right _ _
  have hpow : 0 ≤ (1 - c) ^ (N / 8) := pow_nonneg (by linarith) _
  have key := iterate_squares (f := fun u => densityQuotient η b d s s X u - 1)
    (κ := 1 - c) (c := 0) (c' := 0) (by linarith) (by simp) le_rfl (by positivity)
    (fun B hB hBT a ha hsup y hy => ?_) crude (N / 8) 8 le_rfl
    (by linarith [(nat_div_bounds N).2])
  · refine ⟨(1 - c) ^ (N / 8) * (Cm * (1 + N * Real.exp (2 * L))), by positivity, ?_,
      fun u hu => (key u hu).trans (add_zero _).le⟩
    rw [e2]
    refine le_trans (le_of_eq ?_) (h2 N L hL0 hN)
    ring
  · have hy3 : openSquare y 3 ⊆ openSquare 0 (B + 4) := Norms.square_subset_of_mem hy (by linarith)
    have hy3' : openSquare y 3 ⊆ openSquare 0 N := Norms.square_subset_of_mem hy (by linarith)
    have hav := avgNorm_le_of_sup (by norm_num) cχ fun u hu => hsup u (hy3 hu)
    obtain ⟨Φ, f0, f1, -, f3, f4⟩ := h1 μ Q η P N δ s s X b d h hδ₁' y a hy3' ha hav
    have hΦ := kernel_test hC₁ f1
    rw [hθ, sub_self, add_zero] at f4
    exact unique_step (f := fun u => densityQuotient η b d s s X u - 1) f0
      hΦ.contDiff.continuous hΦ.compact ha
      (fun u hu => hsup u (hy3 (square_two_subset y (hΦ.support hu))))
      ((f3 rfl).trans (by linarith [min_le_left c₀ (1 / 2)])) f4 hsm

theorem _root_.PlanarDrift.Residual.Unique.proof_of (hA : Gauge.Affine.Stmt)
    (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) (hV : Gauge.Divergence.Stmt)
    (hC : Gauge.Current.Stmt) (hF : Residual.Flux.Stmt) (hI : Residual.Identity.Stmt)
    (hM : Residual.Matched.Stmt) (hQ : Residual.QuotientMean.Stmt)
    (hQF : Residual.QuotientField.Stmt) : Residual.Unique.Stmt := by
  have H : Gauges := ⟨hA, hD, hR, hV, hC⟩
  obtain ⟨δ₁, C, hδ₁, hC, h1⟩ := exists_compare H hF hI hQF
  obtain ⟨δ₂, C₂, hδ₂, hC₂, h2⟩ := exists_unique_sup H hM hQ (C * 3) (by positivity)
  refine ⟨min δ₁ δ₂, C₂, by positivity, by linarith,
    fun μ Q η P N δ s X b d h hb hδ hg hg1 hP hN σ hσ φ B hφ => ?_⟩
  obtain ⟨M, hM0, hM1, hsup⟩ := h2 μ Q η P N δ s X b d h hb (hδ.trans (min_le_right _ _)) hg hg1
    hP hN
  obtain ⟨hs, -⟩ := setting_pos h
  have hL0 : 0 ≤ P * Real.log (coupling η Q s)⁻¹ :=
    mul_nonneg hP (Real.log_nonneg ((one_le_inv₀ hg).2 hg1))
  have hN8 : 8 ≤ N := by
    have : (8 : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast hφ.contDiff
  have hB := ckTest_nonneg hφ
  rw [(hF η s σ b X φ h.eta_pos hs hφ2 hφ.compact).1]
  refine (h1 μ Q η P N δ s s X b d h (hδ.trans (min_le_left _ _)) hN8 M hM0 hsup σ hσ φ B
    hφ).trans (mul_le_mul_of_nonneg_right ?_ hB)
  have hθ : (s / s) ^ 2 = 1 := by rw [div_self hs.ne', one_pow]
  rw [hθ, sub_self, zero_mul, add_zero]
  have h3 : |runningDiffusivity μ η s - σ| ≤ 2 :=
    abs_le.2 ⟨by linarith [h.diffusivity.1, hσ.2], by linarith [h.diffusivity.2, hσ.1]⟩
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) hM0) hM1
  linarith [h.delta_le]

end PlanarDrift.Comparison
