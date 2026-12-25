module

public import PlanarDrift.Statements.Flow.Bonds
public import PlanarDrift.Proofs.Flow.Bonds.BornRight
public import PlanarDrift.Proofs.Flow.Bonds.Scale

/-! The data of the Neumann series of the mean resolvent for parameters in the range of Section 7
(§7.3): the free bond, a mean correction and the smallness `Λ ε K ≤ 1/2`. -/

public section

namespace PlanarDrift.FlowBonds

theorem isBond_mono {ℓ : ℝ} {B B' κ M : ℝ} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    (h : IsBond B κ M R) (hB : B ≤ B') : IsBond B' κ M R where
  norm_le x := (h.norm_le x).trans (mul_le_mul_of_nonneg_right hB (weight_nonneg _ _ _ _))
  osc_le x u := (h.osc_le x u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (weight_nonneg _ _ _ _)) (norm_nonneg u))

/-- A constant of the form `D ℓ^D (1 + log K)` is a power of `Z`. -/
theorem Dominates.const_mul_le {Z ε K A : ℝ} {D₀ ℓ : ℕ} (h : Dominates Z ε D₀ K ℓ A) {D : ℕ}
    (hD : D ≤ D₀) : D * (ℓ : ℝ) ^ D ≤ Z ^ (D + 1) := by
  have hZ : 0 ≤ Z := by linarith [h.two_le]
  have h1 : (D : ℝ) ≤ D₀ := by exact_mod_cast hD
  calc _ ≤ Z * Z ^ D := by
        gcongr
        · exact h1.trans h.const_le
        · exact h.side_le
    _ = _ := by ring

theorem exists_small (hF : Flow.FreeBond.Stmt) : ∃ (n : ℕ) (C₀ : ℝ), ∀ L D₀ N : ℕ,
    ∃ (C : ℕ) (g₀ : ℝ) (Z : ℝ → ℝ), 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ), g ≤ g₀ →
      IsRange L g σ K ℓ A → Dominates (Z g) (g ^ (49 / 100 : ℝ)) D₀ K ℓ A ∧ C₀ ≤ Z g ∧
        Z g ^ N ≤ logs C g ∧ Z g ^ N * (g ^ (49 / 100 : ℝ) * K) ≤ 1 ∧
        ∀ (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
          (T : LocalSpace ℓ →L[ℝ] SourceSpace), IsFreeBond σ K ℓ R → IsMeanCorrection ℓ A T →
          Small (1 - (K ^ 2)⁻¹) (Z g ^ n) A (K + ℓ) C₀ R T := by
  obtain ⟨D, hD⟩ := hF
  obtain ⟨C₀, hC₀⟩ := exists_convConst
  obtain ⟨m, hm⟩ := exists_nat_ge C₀
  refine ⟨D + 2, C₀, fun L D₀ N => ?_⟩
  obtain ⟨C, g₀, Z, hg₀, h⟩ := exists_scale L (D₀ + D + m) (N + D + 6)
  refine ⟨C, g₀, Z, hg₀, fun g σ K A ℓ hg hr => ?_⟩
  obtain ⟨hZ, h1, h2⟩ := h g σ K A ℓ hg hr
  have hg0 : 0 < g := hr.g_mem.1
  have hK : 1 ≤ K := hr.length_mem.1
  have hK0 : 0 < K := by linarith
  have hε : 0 < g ^ (49 / 100 : ℝ) := Real.rpow_pos_of_pos hg0 _
  set ε := g ^ (49 / 100 : ℝ)
  have hZ2 := hZ.two_le
  have hZ1 : 1 ≤ Z g := by linarith
  have hZ0 : 0 < Z g := by linarith
  have hεK : 0 < ε * K := by positivity
  have hCZ : C₀ ≤ Z g := by
    refine hm.trans (le_trans ?_ hZ.const_le)
    exact_mod_cast (by omega : m ≤ D₀ + D + m)
  have hC0 : 0 < C₀ := by linarith [hC₀.one_le]
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  refine ⟨⟨hZ.two_le, le_trans ?_ hZ.const_le, hZ.side_le, hZ.log_le, hZ.log_sum_le, hZ.sum_le,
    hZ.size_le⟩, hCZ, (pow_le_pow_right₀ hZ1 (by omega)).trans h1,
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ1 (by omega)) hεK.le).trans h2,
    fun R T hR hT => ?_⟩
  · exact_mod_cast (by omega : D₀ ≤ D₀ + D + m)
  have hb := ((hD σ K ℓ hr.sigma_mem hK hr.three_le).2 R hR).1
  have hi : (K ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
  have hi0 : 0 ≤ (K ^ 2)⁻¹ := by positivity
  refine ⟨isBond_mono hb ?_, hT.norm_le, hT.one, by linarith, by linarith, by positivity,
    hr.size_nonneg, by linarith, hC₀, ?_⟩
  · calc _ ≤ Z g ^ (D + 1) * Z g := by
          gcongr
          · linarith [Real.log_nonneg hK]
          · exact hZ.const_mul_le (by omega)
          · exact hZ.log_le
      _ = _ := by ring
  · have h3 : Z g ^ (D + 6) * (ε * K) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ1 (by omega)) hεK.le).trans h2
    have h4 : Z g ^ (D + 2) * A * (C₀ * (K + ℓ)) ≤ Z g ^ (D + 5) * (ε * K) := by
      calc _ ≤ Z g ^ (D + 2) * (Z g * ε) * (Z g * (Z g * K)) := by
            gcongr
            · exact hZ.size_le
            · exact hZ.sum_le
        _ = _ := by ring
    have h5 : 2 * (Z g ^ (D + 5) * (ε * K)) ≤ Z g ^ (D + 6) * (ε * K) := by
      calc _ ≤ Z g * (Z g ^ (D + 5) * (ε * K)) := by gcongr
        _ = _ := by ring
    linarith

/-- The size of one step of the series. -/
theorem Dominates.step_le {Z ε K A C₀ : ℝ} {D₀ ℓ : ℕ} (h : Dominates Z ε D₀ K ℓ A) (hC : C₀ ≤ Z)
    (hC0 : 0 ≤ C₀) (hA : 0 ≤ A) (hK : 0 ≤ K) (n : ℕ) :
    Z ^ n * A * (C₀ * (K + ℓ)) ≤ Z ^ (n + 3) * (ε * K) := by
  have hZ : 0 ≤ Z := by linarith [h.two_le]
  have hZε := hA.trans h.size_le
  calc _ ≤ Z ^ n * (Z * ε) * (Z * (Z * K)) := by
        gcongr
        · exact h.size_le
        · exact h.sum_le
    _ = _ := by ring

end PlanarDrift.FlowBonds
