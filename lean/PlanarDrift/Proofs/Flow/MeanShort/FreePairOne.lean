module

public import PlanarDrift.Proofs.Flow.MeanShort.PairFree

/-! The free bonds at two lengths satisfy `Pair`, the part of the first order
(`docs/mean-resolvent.md`, second part, the table "Bonds at a distance"; §7.3, §7.6).
-/

public section

open MeasureTheory Set

namespace PlanarDrift.FlowMeanShort

open FlowBonds FlowMeanDot

/-- The shifts of the coefficients of the first order. -/
private theorem exists_slope_shift : ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ K K' : ℝ) (ℓ : ℕ) (x y : Fin 2 → ℤ)
    (j : Fin 2), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → 3 ≤ ℓ → ‖x‖ ≤ ℓ →
    |slo σ K ℓ (x - y) j - slo σ K ℓ (-y) j| ≤ C * (ℓ : ℝ) ^ 3 * (size y)⁻¹ ^ 2 ∧
    |(slo σ K' ℓ (x - y) j - slo σ K ℓ (x - y) j) - (slo σ K' ℓ (-y) j - slo σ K ℓ (-y) j)| ≤
      C * (ℓ : ℝ) ^ 3 * ((1 + Real.log K') * (K ^ 2)⁻¹) := by
  obtain ⟨C, hC, h⟩ := exists_slope
  refine ⟨57 * C, by linarith, fun σ K K' ℓ x y j hσ hK hKK hℓ hx => ?_⟩
  have hC0 : 0 ≤ C := by linarith
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by linarith
  have p1 : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 3 := le_self_pow₀ hℓ1 (by norm_num)
  have p2 : (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 3 := pow_le_pow_right₀ hℓ1 (by norm_num)
  obtain ⟨g0, g1⟩ := FlowMeanDot.gamma_mem hK
  obtain ⟨g0', g1'⟩ := FlowMeanDot.gamma_mem (hK.trans hKK)
  have gs := FlowMeanDot.gamma_sub hK hKK
  set γ := 1 - (K ^ 2)⁻¹ with hγ
  set γ' := 1 - (K' ^ 2)⁻¹ with hγ'
  have hl : 0 ≤ Real.log K' := Real.log_nonneg (hK.trans hKK)
  have hk : 0 ≤ (K ^ 2)⁻¹ := by positivity
  set L := (1 + Real.log K') * (K ^ 2)⁻¹ with hL
  have hkL : (K ^ 2)⁻¹ ≤ L := le_mul_of_one_le_left hk (by linarith)
  have hL0 : 0 ≤ L := hk.trans hkL
  have one : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → ∀ {t b : ℝ}, |t| ≤ b → |c * t| ≤ b := fun h0 h1 t b ht => by
    rw [abs_mul, abs_of_nonneg h0]; exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans ht
  have inv : ∀ a : Plane, 4 * (ℓ : ℝ) < ‖a‖ → ‖a‖⁻¹ ≤ 1 ∧ (‖a‖ ^ 2)⁻¹ ≤ 4 * (1 + ‖a‖)⁻¹ ^ 2 ∧
      (‖a‖ ^ 2)⁻¹ ≤ 1 := fun a ha => by
    refine ⟨inv_le_one_of_one_le₀ (by linarith), ?_,
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))⟩
    calc (‖a‖ ^ 2)⁻¹ = 4 * (2 * ‖a‖)⁻¹ ^ 2 := by ring
      _ ≤ 4 * (1 + ‖a‖)⁻¹ ^ 2 := by gcongr; linarith only [ha, hℓ1]
  constructor
  · refine (far_shift hℓ (P := C) (S := 8 * C * ℓ) (n := 2) hC0 (by positivity)
      (fun a ha _ => ?_) (fun a k ha hk' => ?_) hx y).trans ?_
    · exact one g0 g1 ((h σ K K' j a 0 hσ hK hKK (by linarith)).1.trans
        (mul_le_of_le_one_right hC0 (inv a ha).1))
    · rw [← mul_sub]
      refine one g0 g1 ((((h σ K K' j a k hσ hK hKK (by linarith)).2.2 (by linarith)).1).trans ?_)
      calc _ ≤ C * (4 * (1 + ‖a‖)⁻¹ ^ 2 * (2 * ℓ)) := by gcongr; exact (inv a ha).2.1
        _ = _ := by ring
    · have := (inv_size y).1.le
      calc _ = (8 * C * ℓ + 49 * C * (ℓ : ℝ) ^ 2) * (size y)⁻¹ ^ 2 := by ring
        _ ≤ (8 * C * (ℓ : ℝ) ^ 3 + 49 * C * (ℓ : ℝ) ^ 3) * (size y)⁻¹ ^ 2 := by gcongr
        _ = _ := by ring
  · simp only [slo, far_sub]
    have e : ∀ s t : ℝ, γ' * t - γ * s = γ' * (t - s) + (γ' - γ) * s := fun s t => by ring
    have cor : ∀ {s d : ℝ}, |s| ≤ d → |(γ' - γ) * s| ≤ L * d := fun {s d} hs => by
      rw [abs_mul]; exact mul_le_mul (gs.trans hkL) hs (abs_nonneg _) hL0
    refine (far_shift hℓ (P := 8 * C * ℓ * L) (S := 4 * C * ℓ * L) (n := 0) (by positivity)
      (by positivity) (fun a ha ha' => ?_) (fun a k ha hk' => ?_) hx y).trans ?_
    · rw [e]
      obtain ⟨h1, h2, -⟩ := h σ K K' j a 0 hσ hK hKK (by linarith)
      refine (abs_add_le _ _).trans ((add_le_add (one g0' g1' h2)
        (cor (h1.trans (mul_le_of_le_one_right hC0 (inv a ha).1)))).trans ?_)
      calc _ = C * L * (2 + ‖a‖) := by rw [hL]; ring
        _ ≤ C * L * (8 * ℓ) := by gcongr; linarith
        _ = _ := by ring
    · obtain ⟨h1, h2⟩ := (h σ K K' j a k hσ hK hKK (by linarith)).2.2 (by linarith)
      rw [e, e, show ∀ a b c d : ℝ, γ' * a + (γ' - γ) * b - (γ' * c + (γ' - γ) * d) =
        γ' * (a - c) + (γ' - γ) * (b - d) from fun a b c d => by ring]
      refine (abs_add_le _ _).trans ((add_le_add (one g0' g1' h2)
        (cor (h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg k)
          (inv a ha).2.2) hC0)))).trans ?_)
      calc _ = 2 * C * L * ‖k‖ := by rw [hL]; ring
        _ ≤ 2 * C * L * (2 * ℓ) := by gcongr
        _ = _ := by ring
    · calc _ = 12 * C * ℓ * L := by ring
        _ ≤ 57 * C * (ℓ : ℝ) ^ 3 * L := by gcongr; norm_num
        _ = _ := by ring

/-- The first part of `Pair` for the free bonds. -/
theorem exists_pairOne : ∃ D : ℝ, 1 ≤ D ∧
    ∀ (B F σ K K' : ℝ) (ℓ : ℕ) (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
      (I : SourceSpace →L[ℝ] ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → 3 ≤ ℓ →
      Free B σ K K' ℓ R R' →
      (∀ u, I u = u.integral) → 125 * B * (ℓ : ℝ) ^ 3 ≤ F →
      D * (ℓ : ℝ) ^ 3 * (1 + Real.log K') ≤ F →
      PairOne F K (K' + ℓ) I R R' (slo σ K ℓ) (slo σ K' ℓ) := by
  obtain ⟨D₁, hD₁, h1⟩ := exists_slope_weight
  obtain ⟨D₂, hD₂, h2⟩ := exists_slope_shift
  refine ⟨2 * D₁ + D₂, by linarith,
    fun B F σ K K' ℓ R R' I hσ hK hKK hℓ hfree hI hF hFD => ?_⟩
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
  have hFD' : (2 * D₁ + D₂) * P ≤ F := by rw [hP, ← mul_assoc]; exact hFD
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  have f1 : 2 * D₁ * P ≤ F :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [hD₂]) hP0) hFD'
  have f2 : D₂ * P ≤ F :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [hD₁]) hP0) hFD'
  have fB : B ≤ F := le_trans (by linarith only [hB0, le_mul_of_one_le_right hB0 p3]) hF
  have fB1 : 5 * B * ℓ ≤ F :=
    le_trans (mul_le_mul (by linarith only [hB0]) p1 (by positivity) (by positivity)) hF
  have fD : D₁ ≤ F := by
    linarith only [f1, hD₁, le_mul_of_one_le_right (zero_le_one.trans hD₁) hP1]
  have bw : ∀ {c d t n : ℝ}, c ≤ d → 0 ≤ t → 0 ≤ n → c * t * n ≤ d * t * n := fun h ht hn =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ht) hn
  have hF0 : 0 ≤ F := hB0.trans fB
  obtain ⟨g0, g1⟩ := FlowMeanDot.gamma_mem hK
  obtain ⟨g0', g1'⟩ := FlowMeanDot.gamma_mem hK'
  have gs := FlowMeanDot.gamma_sub hK hKK
  have one : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → ∀ {t b : ℝ}, |t| ≤ b → |c * t| ≤ b := fun h0 h1 t b ht => by
    rw [abs_mul, abs_of_nonneg h0]; exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans ht
  have hosc := hfree.R_osc hK hKK
  have hosc' := hfree.bond'.osc_le
  -- near the origin the coefficients are zero
  have nl : ∀ (f : Fin 2 → ℝ), (∀ j, f j = 0) → lin (ℓ : ℝ) f = 0 := fun f hf => by
    simp [lin, hf]
  have near2 : ∀ (Q : LocalSpace ℓ) (z : Fin 2 → ℤ) (n : ℝ), 0 ≤ n →
      ¬4 * (ℓ : ℝ) < ‖latticePoint z‖ → Q.osc ≤ B * Bg.weight 1 (1 / 4) (K' + ℓ) z * n →
      Q.osc ≤ F * Bg.weight 2 (1 / 4) (K' + ℓ) z * n := fun Q z n hn hz h => by
    have w2 := w 2 (1 / 4) (K' + ℓ) z
    refine h.trans ?_
    rw [← size_mul_weight 1]
    calc _ ≤ B * (5 * ℓ * Bg.weight 2 (1 / 4) (K' + ℓ) z) * n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (size_near hℓ hz) w2) hB0) hn
      _ = 5 * B * ℓ * Bg.weight 2 (1 / 4) (K' + ℓ) z * n := by ring
      _ ≤ _ := bw fB1 w2 hn
  have near3 : ∀ (z : Fin 2 → ℤ) (v : SourceSpace), ¬4 * (ℓ : ℝ) < ‖latticePoint z‖ →
      (R' z v - R z v).osc ≤ F * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 4) (K' + ℓ) z * ‖v‖ :=
    fun z v hz => by
      have w0 := w 0 (1 / 4) (K' + ℓ) z
      have hz' := size_near hℓ hz
      refine (hfree.sub z v).trans ?_
      calc _ ≤ B * (K ^ 2)⁻¹ * (5 * ℓ * Bg.weight 0 (1 / 4) (K' + ℓ) z) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hz' w0) (mul_nonneg hB0 hk)) (norm_nonneg v)
        _ = 5 * B * ℓ * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 4) (K' + ℓ) z * ‖v‖ := by ring
        _ ≤ _ := bw (mul_le_mul_of_nonneg_right fB1 hk) w0 (norm_nonneg v)
  constructor
  · exact fun z v => (hosc z v).trans (bw fB (w _ _ _ _) (norm_nonneg v))
  · exact fun z v => (hosc' z v).trans (bw fB (w _ _ _ _) (norm_nonneg v))
  · exact fun z v => (hfree.sub z v).trans (bw (mul_le_mul_of_nonneg_right fB hk)
      (mul_nonneg (size_pos z).le (w _ _ _ _)) (norm_nonneg v))
  · intro z v
    by_cases hz : 4 * (ℓ : ℝ) < ‖latticePoint z‖
    · have e : I v • lin ℓ (slo σ K ℓ z) = ((1 - (K ^ 2)⁻¹) * v.integral) • ∑ j,
          freeSlope σ K j (latticePoint z) • LocalSpace.coord ℓ j := by
        simp only [lin, slo, far_pos hz, hI, Fin.sum_univ_two]; module
      rw [e]
      refine (hfree.exp z v hz).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
      exact mul_le_mul fB (weight_free_le hK hKK ℓ 2 z) (w _ _ _ _) hF0
    · rw [nl (slo σ K ℓ z) fun j => far_neg hz, smul_zero, sub_zero]
      exact (near2 _ z _ (norm_nonneg v) hz (hosc z v))
  · intro z v
    by_cases hz : 4 * (ℓ : ℝ) < ‖latticePoint z‖
    · have e : I v • lin ℓ (slo σ K' ℓ z) = ((1 - (K' ^ 2)⁻¹) * v.integral) • ∑ j,
          freeSlope σ K' j (latticePoint z) • LocalSpace.coord ℓ j := by
        simp only [lin, slo, far_pos hz, hI, Fin.sum_univ_two]; module
      rw [e]
      exact (hfree.exp' z v hz).trans (bw fB (w _ _ _ _) (norm_nonneg v))
    · rw [nl (slo σ K' ℓ z) fun j => far_neg hz, smul_zero, sub_zero]
      exact (near2 _ z _ (norm_nonneg v) hz (hosc' z v))
  · intro z v
    by_cases hz : 4 * (ℓ : ℝ) < ‖latticePoint z‖
    · have e : I v • lin ℓ (fun j => slo σ K' ℓ z j - slo σ K ℓ z j) = v.integral • ∑ j,
          ((1 - (K' ^ 2)⁻¹) * freeSlope σ K' j (latticePoint z) -
            (1 - (K ^ 2)⁻¹) * freeSlope σ K j (latticePoint z)) • LocalSpace.coord ℓ j := by
        simp only [lin, slo, far_pos hz, hI]
      rw [e]
      exact (hfree.sub_exp z v hz).trans
        (bw (mul_le_mul_of_nonneg_right fB hk) (w _ _ _ _) (norm_nonneg v))
    · rw [nl _ fun j => by rw [slo, slo, far_neg hz, far_neg hz, sub_zero], smul_zero, sub_zero]
      exact near3 z v hz
  · intro z j
    have w1 := w 1 (1 / 4) (K' + ℓ) z
    by_cases hz : 4 * (ℓ : ℝ) < ‖latticePoint z‖
    · rw [slo, far_pos hz]
      refine (one g0 g1 (h1 σ K K' ℓ j z hσ hK hKK hℓ hz).1).trans ?_
      exact mul_le_mul_of_nonneg_right fD w1
    · rw [slo, far_neg hz, abs_zero]; positivity
  · intro z j
    have w1 := w 1 (1 / 4) (K' + ℓ) z
    by_cases hz : 4 * (ℓ : ℝ) < ‖latticePoint z‖
    · rw [slo, far_pos hz]
      refine (one g0' g1' (h1 σ K' K' ℓ j z hσ hK' le_rfl hℓ hz).1).trans ?_
      exact mul_le_mul_of_nonneg_right fD w1
    · rw [slo, far_neg hz, abs_zero]; positivity
  · intro z j
    have w0 := w 0 (1 / 4) (K' + ℓ) z
    have hz0 := (size_pos z).le
    by_cases hz : 4 * (ℓ : ℝ) < ‖latticePoint z‖
    · rw [slo, slo, far_pos hz, far_pos hz]
      obtain ⟨a1, a2⟩ := h1 σ K K' ℓ j z hσ hK hKK hℓ hz
      have e : ∀ s t : ℝ, (1 - (K' ^ 2)⁻¹) * t - (1 - (K ^ 2)⁻¹) * s =
          (1 - (K' ^ 2)⁻¹) * (t - s) + ((1 - (K' ^ 2)⁻¹) - (1 - (K ^ 2)⁻¹)) * s :=
        fun s t => by ring
      rw [e]
      have a3 : Bg.weight 1 (1 / 4) (K' + ℓ) z ≤ size z * Bg.weight 0 (1 / 4) (K' + ℓ) z :=
        (weight_mono zero_le_one (by norm_num) le_rfl hM le_rfl z).trans
          (le_mul_of_one_le_left w0 (one_le_size z))
      refine (abs_add_le _ _).trans ((add_le_add (one g0' g1' a2) (?_ : _ ≤ (K ^ 2)⁻¹ *
        (D₁ * P * (size z * Bg.weight 0 (1 / 4) (K' + ℓ) z)))).trans ?_)
      · rw [abs_mul]
        refine mul_le_mul gs (a1.trans ?_) (abs_nonneg _) hk
        exact mul_le_mul (le_mul_of_one_le_right (by linarith) hP1) a3 (w _ _ _ _)
          (mul_nonneg (by linarith) (by linarith))
      · have hsw := mul_nonneg hz0 w0
        have hD : D₁ * (1 + Real.log K') ≤ D₁ * P :=
          mul_le_mul_of_nonneg_left hPl (zero_le_one.trans hD₁)
        calc _ ≤ D₁ * P * (K ^ 2)⁻¹ * (size z * Bg.weight 0 (1 / 4) (K' + ℓ) z) +
              (K ^ 2)⁻¹ * (D₁ * P * (size z * Bg.weight 0 (1 / 4) (K' + ℓ) z)) :=
              add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hk) hsw) le_rfl
          _ = 2 * D₁ * P * (K ^ 2)⁻¹ * (size z * Bg.weight 0 (1 / 4) (K' + ℓ) z) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f1 hk) hsw
    · rw [slo, slo, far_neg hz, far_neg hz, sub_zero, abs_zero]; positivity
  · exact fun z j => far_odd (fun p => by rw [FlowMeanDot.slope_neg]; ring) z
  · exact fun z j => far_odd (fun p => by rw [FlowMeanDot.slope_neg]; ring) z
  · intro x y hx j
    refine (h2 σ K K' ℓ x y j hσ hK hKK hℓ hx).1.trans ?_
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hP3 (zero_le_one.trans hD₂)).trans f2) (sq_nonneg _)
  · intro x y hx j
    refine (h2 σ K K' ℓ x y j hσ hK hKK hℓ hx).2.trans ?_
    calc _ = D₂ * P * (K ^ 2)⁻¹ := by rw [hP]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right f2 hk

end PlanarDrift.FlowMeanShort
