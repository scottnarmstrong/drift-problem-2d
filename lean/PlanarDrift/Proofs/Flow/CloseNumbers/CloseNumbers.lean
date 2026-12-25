module

public import PlanarDrift.Proofs.Flow.ComparisonB.CloseNumbers
public import PlanarDrift.Proofs.Flow.Series.Range

/-! Proof of `FlowClose.CloseNumbers`, the numbers in the proof of `FlowClose.CloseDet`,
§7.7. One power `Λ` of logarithms bounds all constants and the powers of `ℓ`, and
`Λ g^a → 0` for `a > 0`. -/

public section

open Set Filter Topology

namespace PlanarDrift.FlowClose

private theorem exp_neg_le_pow {g y : ℝ} (hg : 0 < g) (h : 50 * Real.log g⁻¹ ≤ y) :
    Real.exp (-y) ≤ g ^ 50 := by
  have e : g ^ 50 = Real.exp (50 * Real.log g) := by
    rw [← Real.exp_log (pow_pos hg 50), Real.log_pow]
    norm_num
  rw [e, Real.exp_le_exp]
  rw [Real.log_inv] at h
  linarith

private theorem eventually_logs_le_one (B : ℝ) (T : ℕ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), B * (logs T g * g ^ p) ≤ 1 := by
  simpa using eventually_const_logs_mul_rpow_le B T hp

/-- For small `g` all eleven bounds hold, §7.7. -/
theorem closeNumbers : CloseNumbers := by
  intro c δ X C₀ n L N hc hδ
  obtain ⟨a, ha⟩ := FlowSeries.exists_pow_le_logs L n
  set T := ⌈X⌉₊ + ⌈C₀⌉₊ + N + a + L + 1 with hT
  obtain ⟨r, hr, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((eventually_logs_le_one 4 T one_pos).and
      ((eventually_logs_le_one 1 T (p := 1 / 3) (by norm_num)).and
      ((eventually_logs_le_one 32000 T (p := 2 / 3) (by norm_num)).and
      ((eventually_logs_le_one δ⁻¹ T (p := 49 / 100) (by norm_num)).and
      (eventually_logs_le_one 1 T (p := 49 / 100) (by norm_num))))))
  have hr : 0 < r := hr
  refine ⟨r / 2, by positivity, fun g σ K A ℓ hgr hR hℓ => ?_⟩
  have hg := hR.g_mem
  have hg0 : 0 < g := hg.1
  obtain ⟨e1, e2, e3, e4, e5⟩ := h ⟨hg0, by linarith⟩
  have mono : ∀ {b : ℕ}, b ≤ T → logs b g ≤ logs T g := fun hb => FlowSeries.logs_mono hg hb
  have hX := (FlowSeries.le_logs_ceil hg X).trans (mono (by omega))
  have hC := (FlowSeries.le_logs_ceil hg C₀).trans (mono (by omega))
  have hN : logs N g ≤ logs T g := mono (by omega)
  have hL : logs L g ≤ logs T g := mono (by omega)
  have hn : (ℓ : ℝ) ^ n ≤ logs T g :=
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) hR.side_le n).trans (ha g hg)).trans (mono (by omega))
  have hlog : 1 + Real.log g⁻¹ ≤ logs T g := by
    simpa [logs] using mono (b := 1) (by omega)
  have hlog0 := FlowSeries.one_le_base hg
  have hside := hR.side_le.trans hL
  have hK := hR.length_mem
  have hA := hR.size_le
  set Λ := logs T g
  have hΛ : 1 ≤ Λ := hlog0.trans hlog
  set q := g ^ (49 / 100 : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos hg0 _
  -- all powers of `g` in terms of `v = g^{-1/3}`
  set v := g ^ (-(1 / 3) : ℝ) with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos hg0 _
  have v1 : g ^ (1 / 3 : ℝ) = v⁻¹ := by rw [hv, Real.rpow_neg hg0.le, inv_inv]
  have v2 : g ^ (2 / 3 : ℝ) = (v ^ 2)⁻¹ := by
    rw [← inv_pow, ← v1, ← Real.rpow_mul_natCast hg0.le]; norm_num
  have v3 : g⁻¹ = v ^ 3 := by
    rw [hv, ← Real.rpow_mul_natCast hg0.le, ← Real.rpow_neg_one]; norm_num
  rw [Real.rpow_one] at e1
  have f1 : 4 * Λ ≤ g⁻¹ := by
    rw [← one_div, le_div_iff₀ hg0]; linarith only [e1]
  have f2 : Λ ≤ v := by
    rw [v1, one_mul, ← div_eq_mul_inv, div_le_one hv0] at e2; exact e2
  have f3 : 32000 * Λ ≤ v ^ 2 := by
    rw [v2, ← mul_assoc, ← div_eq_mul_inv, div_le_one (by positivity)] at e3; exact e3
  have hM : K + ℓ ≤ 4 * v := by linarith only [hK.2, hside, f2]
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hM0 : 0 < K + ℓ := by linarith only [hK.1, hℓ0]
  have f4 : 32000 * Λ * v ≤ g⁻¹ := by
    rw [v3, pow_succ]; exact mul_le_mul_of_nonneg_right f3 hv0.le
  have f5 : q ≤ Λ * q := le_mul_of_one_le_left hq.le hΛ
  have f6 : Λ * q ≤ 1 := by rwa [one_mul] at e5
  have f7 : K + ℓ ≤ g⁻¹ :=
    hM.trans <| (mul_le_mul_of_nonneg_right (by linarith only [hΛ]) hv0.le).trans f4
  refine ⟨by linarith only [hX, f1, hΛ], by linarith only [hC, f1, hΛ],
    by linarith only [hN, f1, hΛ], by linarith only [hn, f1, hΛ],
    by linarith only [hside, f1], f7, ?_, (mul_le_mul_of_nonneg_right hn hq.le).trans f6,
    hA.trans ((mul_le_mul_of_nonneg_right hL hq.le).trans f6), exp_neg_le_pow hg0 ?_,
    exp_neg_le_pow hg0 ?_⟩
  · rw [← div_eq_inv_mul, div_le_one hδ] at e4
    exact f5.trans e4
  · rw [le_div_iff₀ (by positivity)]
    have hlogΛ : Real.log g⁻¹ ≤ Λ := by linarith only [hlog]
    calc 50 * Real.log g⁻¹ * (80 * (K + ℓ)) ≤ 50 * Λ * (80 * (4 * v)) := by gcongr
      _ ≤ g⁻¹ / 2 := by linarith only [f4]
  · calc 50 * Real.log g⁻¹ = c * (50 / c * Real.log g⁻¹) := by field_simp
      _ ≤ c * ℓ := by gcongr

end PlanarDrift.FlowClose
