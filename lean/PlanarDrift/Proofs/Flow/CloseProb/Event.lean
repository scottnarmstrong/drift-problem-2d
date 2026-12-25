module

public import PlanarDrift.Proofs.Flow.CloseProb.Tools

/-! The bad event in the proof of `Flow.Close.Stmt`, §7.7, with `G = g⁻¹`: some cell near the
origin is not good, or a majorant of the displacements near the origin is above `G⁵`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowCloseProb

variable {μ : Measure Drift} {G C : ℝ}

/-- Markov's inequality with the moment of order 60. -/
theorem markov {F : Drift → ℝ≥0∞} (hF : Measurable F) (hG : 1 ≤ G) (hC : C ≤ G)
    (h : ∫⁻ b, F b ^ 60 ∂μ ≤ ENNReal.ofReal (C * G ^ 80)) :
    μ {b | ENNReal.ofReal (G ^ 5) ≤ F b} ≤ ENNReal.ofReal (G ^ 150)⁻¹ := by
  have hG0 : 0 < G := by linarith
  have h1 := mul_meas_ge_le_lintegral₀ (μ := μ) (hF.pow_const 60).aemeasurable
    (ENNReal.ofReal (G ^ 5) ^ 60)
  have h2 : {b | ENNReal.ofReal (G ^ 5) ≤ F b} ⊆
      {b | ENNReal.ofReal (G ^ 5) ^ 60 ≤ F b ^ 60} := fun b hb => by
    simp only [mem_ofPred_eq] at hb ⊢
    gcongr
  have h3 : ENNReal.ofReal (G ^ 5) ^ 60 = ENNReal.ofReal (G ^ 300) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul]
  rw [h3] at h1 h2
  have h4 : ENNReal.ofReal (G ^ 300)⁻¹ * ENNReal.ofReal (G ^ 300) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  calc _ ≤ μ {b | ENNReal.ofReal (G ^ 300) ≤ F b ^ 60} := measure_mono h2
    _ = ENNReal.ofReal (G ^ 300)⁻¹ * (ENNReal.ofReal (G ^ 300) *
        μ {b | ENNReal.ofReal (G ^ 300) ≤ F b ^ 60}) := by rw [← mul_assoc, h4, one_mul]
    _ ≤ ENNReal.ofReal (G ^ 300)⁻¹ * ENNReal.ofReal (C * G ^ 80) := by gcongr; exact h1.trans h
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : C * G ^ 80 ≤ G ^ 150 := calc
        _ ≤ G * G ^ 80 := by gcongr
        _ = G ^ 81 := by ring
        _ ≤ _ := pow_le_pow_right₀ hG (by norm_num)
      calc _ ≤ (G ^ 300)⁻¹ * G ^ 150 := by gcongr
        _ = _ := by field_simp

/-- The bad event is contained in a measurable set of small probability. -/
theorem exists_event {P : (Fin 2 → ℤ) → Drift → Prop} {F₁ F₂ : (Fin 2 → ℤ) → Drift → ℝ≥0∞} {M : ℕ}
    (hG : 10 ^ 6 ≤ G) (hC : C ≤ G) (hM : (M : ℝ) ≤ 9 * G + 1)
    (hP : ∀ z, μ {b | ¬P z b} ≤ ENNReal.ofReal (G ^ 150)⁻¹)
    (h₁ : ∀ z, Measurable (F₁ z)) (h₂ : ∀ z, Measurable (F₂ z))
    (m₁ : ∀ z, ∫⁻ b, F₁ z b ^ 60 ∂μ ≤ ENNReal.ofReal (C * G ^ 80))
    (m₂ : ∀ z, ∫⁻ b, F₂ z b ^ 60 ∂μ ≤ ENNReal.ofReal (C * G ^ 80)) :
    ∃ B : Set Drift, MeasurableSet B ∧ μ B ≤ ENNReal.ofReal (G ^ 145)⁻¹ ∧ ∀ b ∉ B, ∀ z ∈ box M,
      P z b ∧ F₁ z b ≤ ENNReal.ofReal (G ^ 5) ∧ F₂ z b ≤ ENNReal.ofReal (G ^ 5) := by
  have hG1 : 1 ≤ G := by linarith
  have hG0 : 0 < G := by linarith
  set p := ENNReal.ofReal (G ^ 150)⁻¹ with hp
  let T : (Fin 2 → ℤ) → Set Drift := fun z => toMeasurable μ {b | ¬P z b} ∪
    ({b | ENNReal.ofReal (G ^ 5) ≤ F₁ z b} ∪ {b | ENNReal.ofReal (G ^ 5) ≤ F₂ z b})
  refine ⟨⋃ z ∈ box M, T z, Finset.measurableSet_biUnion _ fun z _ =>
    (measurableSet_toMeasurable _ _).union ((measurableSet_le measurable_const (h₁ z)).union
      (measurableSet_le measurable_const (h₂ z))), ?_, fun b hb z hz => ?_⟩
  · have hT : ∀ z, μ (T z) ≤ 3 * p := fun z => calc
      _ ≤ p + (p + p) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ ((measure_union_le _ _).trans
          (add_le_add (markov (h₁ z) hG1 hC (m₁ z)) (markov (h₂ z) hG1 hC (m₂ z)))))
        rw [measure_toMeasurable]
        exact hP z
      _ = _ := by ring
    calc _ ≤ ∑ z ∈ box M, μ (T z) := measure_biUnion_finset_le _ _
      _ ≤ ∑ z ∈ box M, 3 * p := Finset.sum_le_sum fun z _ => hT z
      _ = ENNReal.ofReal (((2 * M + 1) ^ 2 : ℕ) * (3 * (G ^ 150)⁻¹)) := by
        rw [Finset.sum_const, card_box, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        push_cast
        have h1 : (2 * (M : ℝ) + 1) ^ 2 ≤ (20 * G) ^ 2 := by gcongr; linarith
        have h2 : (20 * G) ^ 2 * 3 ≤ G ^ 5 := calc
          _ = 1200 * G ^ 2 := by ring
          _ ≤ G * G ^ 2 := by gcongr; linarith
          _ = G ^ 3 := by ring
          _ ≤ _ := pow_le_pow_right₀ hG1 (by norm_num)
        calc _ ≤ (20 * G) ^ 2 * (3 * (G ^ 150)⁻¹) := by gcongr
          _ = (20 * G) ^ 2 * 3 * (G ^ 150)⁻¹ := by ring
          _ ≤ G ^ 5 * (G ^ 150)⁻¹ := by gcongr
          _ = _ := by field_simp
  · have h : b ∉ T z := fun h => hb (mem_biUnion (s := (box M : Set (Fin 2 → ℤ))) hz h)
    simp only [T, mem_union, not_or, mem_ofPred_eq, not_le] at h
    refine ⟨?_, h.2.1.le, h.2.2.le⟩
    by_contra hn
    exact h.1 (subset_toMeasurable μ _ hn)

/-- The second moment of the majorant of the mean square. -/
theorem majorant_sq_le [IsProbabilityMeasure μ] {F₁ F₂ : Drift → ℝ≥0∞} (hG : 10 ^ 6 ≤ G)
    (h₁ : Measurable F₁) (h₂ : Measurable F₂) (m₁ : ∫⁻ b, F₁ b ^ 4 ∂μ ≤ ENNReal.ofReal (G ^ 16))
    (m₂ : ∫⁻ b, F₂ b ^ 4 ∂μ ≤ ENNReal.ofReal (G ^ 16)) :
    ∫⁻ b, ((2 * (F₂ b + 2 * F₁ b + ENNReal.ofReal (G ^ 4) + ENNReal.ofReal (G ^ 4))) ^ 2) ^ 2 ∂μ ≤
      ENNReal.ofReal (G ^ 20) := by
  have hG0 : 0 < G := by linarith
  set E := ENNReal.ofReal (G ^ 4) with hE
  have hE4 : E ^ 4 = ENNReal.ofReal (G ^ 16) := by
    rw [hE, ← ENNReal.ofReal_pow (by positivity), ← pow_mul]
  have h : ∀ b, ((2 * (F₂ b + 2 * F₁ b + E + E)) ^ 2) ^ 2 ≤
      256 * F₂ b ^ 4 + (65536 * F₁ b ^ 4 + 65536 * E ^ 4) := fun b => by
    calc _ = 2 ^ 4 * (F₂ b + (2 * F₁ b + 2 * E)) ^ 4 := by ring
      _ ≤ 2 ^ 4 * (2 ^ 4 * (F₂ b ^ 4 + 2 ^ 4 * ((2 * F₁ b) ^ 4 + (2 * E) ^ 4))) := by
        gcongr
        refine (add_pow_le _ _ 4).trans ?_
        gcongr
        exact add_pow_le _ _ 4
      _ = _ := by ring
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_left ((h₂.pow_const 4).const_mul _),
    lintegral_add_left ((h₁.pow_const 4).const_mul _), lintegral_const_mul _ (h₂.pow_const 4),
    lintegral_const_mul _ (h₁.pow_const 4), lintegral_const, measure_univ, mul_one, hE4]
  calc _ ≤ 256 * ENNReal.ofReal (G ^ 16) + (65536 * ENNReal.ofReal (G ^ 16) +
        65536 * ENNReal.ofReal (G ^ 16)) := by gcongr
    _ = ENNReal.ofReal (131328 * G ^ 16) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 ≤ G ^ 3 := one_le_pow₀ (by linarith)
        calc _ ≤ G * G ^ 16 := by gcongr; linarith
          _ ≤ G * G ^ 16 * G ^ 3 := le_mul_of_one_le_right (by positivity) h1
          _ = _ := by ring

end PlanarDrift.FlowCloseProb

end
