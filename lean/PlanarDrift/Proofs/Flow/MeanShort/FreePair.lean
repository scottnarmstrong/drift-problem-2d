module

public import PlanarDrift.Proofs.Flow.MeanShort.SecondOrder
public import PlanarDrift.Proofs.Flow.MeanShort.FreePairOne

/-! The free bonds at two lengths satisfy `Pair` (`docs/mean-resolvent.md`, second part,
the table "Bonds at a distance"; §7.3, §7.6). -/

public section

open MeasureTheory Set

namespace PlanarDrift.FlowMeanShort

open FlowBonds FlowMeanDot

/-- The free bonds satisfy `Pair`. -/
theorem exists_pair (hB : Flow.SpaceBasic.Stmt) : ∃ D : ℝ, 1 ≤ D ∧
    ∀ (B F σ K K' : ℝ) (ℓ : ℕ) (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
      (s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ) (ρ : SourceSpace →L[ℝ] SourceSpace)
      (I : SourceSpace →L[ℝ] ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → 3 ≤ ℓ →
      Free B σ K K' ℓ R R' → IsFreeBond σ K ℓ R → IsFreeBond σ K' ℓ R' → IsReflection s ρ →
      (∀ u, I u = u.integral) → 125 * B * (ℓ : ℝ) ^ 3 ≤ F →
      D * (ℓ : ℝ) ^ 3 * (1 + Real.log K') ≤ F →
      Pair F K (K' + ℓ) I ρ R R' (slo σ K ℓ) (slo σ K' ℓ) (sect σ K ℓ) (sect σ K' ℓ) := by
  obtain ⟨D₃, hD₃, h3⟩ := exists_second hB
  obtain ⟨D₁, hD₁, h1⟩ := exists_pairOne
  refine ⟨D₁ + D₃, by linarith,
    fun B F σ K K' ℓ R R' s ρ I hσ hK hKK hℓ hfree hR hR' hs hI hF hFD => ?_⟩
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by linarith
  have hB1 := hfree.B_ge
  have hB0 : 0 ≤ B := by linarith
  have hK' := hK.trans hKK
  have hM := side_pos hK hKK ℓ
  have hl : 0 ≤ Real.log K' := Real.log_nonneg hK'
  have hk : 0 ≤ (K ^ 2)⁻¹ := by positivity
  have w := weight_nonneg
  have p3 : 1 ≤ (ℓ : ℝ) ^ 3 := one_le_pow₀ hℓ1
  have p1 : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 3 := le_self_pow₀ hℓ1 (by norm_num)
  have p2 : (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 3 := pow_le_pow_right₀ hℓ1 (by norm_num)
  set P := (ℓ : ℝ) ^ 3 * (1 + Real.log K') with hP
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le p3 (by linarith)
  have hP3 : (ℓ : ℝ) ^ 3 ≤ P := le_mul_of_one_le_right (by linarith) (by linarith)
  have hPl : 1 + Real.log K' ≤ P := le_mul_of_one_le_left (by linarith) p3
  have hFD' : (D₁ + D₃) * P ≤ F := by rw [hP, ← mul_assoc]; exact hFD
  have f1 : D₁ * P ≤ F := le_trans (by gcongr; linarith) hFD'
  have f3 : D₃ * P ≤ F := le_trans (by gcongr; linarith) hFD'
  have hBℓ : B ≤ B * (ℓ : ℝ) ^ 3 := le_mul_of_one_le_right hB0 p3
  have fB : B ≤ F := le_trans (by linarith only [hBℓ, hB0]) hF
  have fB2 : 25 * B * (ℓ : ℝ) ^ 2 ≤ F := le_trans
    (by linarith only [mul_le_mul_of_nonneg_left p2 hB0, hBℓ, hB0]) hF
  have fD : D₃ ≤ F := le_trans (le_mul_of_one_le_right (by linarith only [hD₃]) hP1) f3
  have hF0 : 0 ≤ F := hB0.trans fB
  have hosc := hfree.R_osc hK hKK
  have hosc' := hfree.bond'.osc_le
  have zero : ∀ q, ρ q = -q → q.IsOdd ∧ q.integral = 0 := fun q hq => by
    refine ⟨(hs.isOdd_iff hB q).2 hq, ?_⟩
    have h1 := hs.integral_ρ q
    rw [hq, ← hI, ← hI, map_neg] at h1
    rw [← hI]; linarith
  have sone := fun q hq => (h3 σ K K' ℓ R R' q hσ hK hKK hℓ hR hR' (zero q hq).2).1
  have sone' := fun q hq => (h3 σ K' K' ℓ R' R' q hσ hK' le_rfl hℓ hR' hR' (zero q hq).2).1
  have stwo := fun q hq => (h3 σ K K' ℓ R R' q hσ hK hKK hℓ hR hR' (zero q hq).2).2
  have s0 : ∀ z : Fin 2 → ℤ, 0 ≤ (size z)⁻¹ := fun z => (inv_size z).1.le
  -- near the origin the coefficients are zero
  have nl : ∀ (f : Fin 2 → ℝ), (∀ j, f j = 0) → lin (ℓ : ℝ) f = 0 := fun f hf => by
    simp [lin, hf]
  have near1 : ∀ z : Fin 2 → ℤ, ¬4 * (ℓ : ℝ) < ‖latticePoint z‖ → 1 ≤ 5 * ℓ * (size z)⁻¹ :=
    fun z hz => by
      rw [← div_eq_mul_inv, le_div_iff₀ (size_pos z), one_mul]
      exact size_near hℓ hz
  have near2 : ∀ (Q : LocalSpace ℓ) (z : Fin 2 → ℤ) (n : ℝ), 0 ≤ n →
      ¬4 * (ℓ : ℝ) < ‖latticePoint z‖ → Q.osc ≤ B * Bg.weight 1 (1 / 4) (K' + ℓ) z * n →
      Q.osc ≤ F * (size z)⁻¹ ^ 3 * n := fun Q z n hn hz h => by
    have h5 := weight_le_one (a := 1) (κ := 1 / 4) (by norm_num) hM z
    refine h.trans ?_
    calc _ ≤ B * (5 * ℓ * (size z)⁻¹) ^ 3 * n := by
          gcongr; exact h5.trans (one_le_pow₀ (near1 z hz))
      _ = 125 * B * (ℓ : ℝ) ^ 3 * (size z)⁻¹ ^ 3 * n := by ring
      _ ≤ _ := by have := s0 z; gcongr
  have near3 : ∀ (z : Fin 2 → ℤ) (v : SourceSpace), ¬4 * (ℓ : ℝ) < ‖latticePoint z‖ →
      (R' z v - R z v).osc ≤ F * (K ^ 2)⁻¹ * (size z)⁻¹ * ‖v‖ := fun z v hz => by
    have w0 := w 0 (1 / 4) (K' + ℓ) z
    have hz' := size_near hℓ hz
    refine (hfree.sub z v).trans ?_
    have h5 := weight_le_one (a := 0) (κ := 1 / 4) (by norm_num) hM z
    calc _ ≤ B * (K ^ 2)⁻¹ * (5 * ℓ * (5 * ℓ * (size z)⁻¹)) * ‖v‖ := by
          gcongr; exact h5.trans (near1 z hz)
      _ = 25 * B * (ℓ : ℝ) ^ 2 * (K ^ 2)⁻¹ * (size z)⁻¹ * ‖v‖ := by ring
      _ ≤ _ := by have := s0 z; gcongr
  have bw : ∀ {c d t n : ℝ}, c ≤ d → 0 ≤ t → 0 ≤ n → c * t * n ≤ d * t * n := fun h ht hn =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ht) hn
  refine ⟨h1 B F σ K K' ℓ R R' I hσ hK hKK hℓ hfree hI hF (by rwa [mul_assoc, ← hP]), ?_⟩
  constructor
  · intro z q hq
    by_cases hz : 4 * (ℓ : ℝ) < ‖latticePoint z‖
    · refine ((sone q hq).third z hz).trans (bw (le_trans (by gcongr) f3)
        (pow_nonneg (s0 z) 3) (norm_nonneg q))
    · rw [nl (sect σ K ℓ z q) fun j => far_neg hz, sub_zero]
      exact (near2 _ z _ (norm_nonneg q) hz (hosc z q))
  · intro z q hq
    by_cases hz : 4 * (ℓ : ℝ) < ‖latticePoint z‖
    · refine ((sone' q hq).third z hz).trans (bw (le_trans (by gcongr) f3)
        (pow_nonneg (s0 z) 3) (norm_nonneg q))
    · rw [nl (sect σ K' ℓ z q) fun j => far_neg hz, sub_zero]
      exact (near2 _ z _ (norm_nonneg q) hz (hosc' z q))
  · intro z q hq
    by_cases hz : 4 * (ℓ : ℝ) < ‖latticePoint z‖
    · refine ((stwo q hq).third z hz).trans ?_
      have := s0 z
      calc _ = D₃ * P * (K ^ 2)⁻¹ * (size z)⁻¹ * ‖q‖ := by rw [hP]; ring
        _ ≤ _ := by gcongr
    · rw [nl _ fun j => by rw [sect, sect, far_neg hz, far_neg hz, sub_zero], sub_zero]
      exact near3 z q hz
  · exact fun z q hq j => ((sone q hq).sec z j).trans (bw fD
      (pow_nonneg (s0 z) 2) (norm_nonneg q))
  · exact fun z q hq j => ((sone' q hq).sec z j).trans (bw fD
      (pow_nonneg (s0 z) 2) (norm_nonneg q))
  · intro z q hq j
    refine ((stwo q hq).sec z j).trans ?_
    calc _ ≤ D₃ * (P * (K ^ 2)⁻¹) * ‖q‖ := by gcongr
      _ = D₃ * P * (K ^ 2)⁻¹ * ‖q‖ := by ring
      _ ≤ _ := by gcongr
  · exact fun z q hq j => sect_even (zero q hq).1 z j
  · exact fun z q hq j => sect_even (zero q hq).1 z j
  · intro x y hx q hq j
    exact ((sone q hq).shift x y hx j).trans (bw (le_trans (by gcongr) f3)
      (pow_nonneg (s0 y) 3) (norm_nonneg q))
  · intro x y hx q hq j
    refine ((stwo q hq).shift x y hx j).trans ?_
    have := s0 y
    calc _ = D₃ * P * (K ^ 2)⁻¹ * (size y)⁻¹ * ‖q‖ := by rw [hP]; ring
      _ ≤ _ := by gcongr

end PlanarDrift.FlowMeanShort
