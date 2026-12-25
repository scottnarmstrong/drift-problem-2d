module

public import PlanarDrift.Proofs.Flow.Bonds.FreeConv

/-! The four bounds of `Flow.FreeBond.Stmt` ((7.20), §7.6) for the part `γG` of the free
bond, at one length and for the difference of two lengths. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarDrift.FlowBonds

/-- The position of a point `z` of the square of side `ℓ + 3` around the point `x`. -/
theorem position {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {a z : Plane} (hz : z ∈ openSquare a (ℓ + 3)) :
    1 + ‖a‖ ≤ ‖z‖ + 3 * ℓ ∧ 1 + ‖z‖ ≤ 2 * ℓ * (1 + ‖a‖) ∧
      (4 * (ℓ : ℝ) < ‖a‖ → (1 + ‖a‖) / 2 ≤ ‖z‖) := by
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 := norm_square_le hz
  have h2 := norm_sub_norm_le z a
  have h3 := norm_sub_norm_le a z
  rw [norm_sub_rev] at h3
  have h4 := norm_nonneg a
  refine ⟨by linarith, by nlinarith, fun h => by linarith⟩

theorem inv_mul_weight_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (κ M : ℝ) (x : Fin 2 → ℤ) {z : Plane}
    (hz : z ∈ openSquare (latticePoint x) (ℓ + 3)) (hz0 : z ≠ 0) :
    ‖z‖⁻¹ * Bg.weight 0 κ M x ≤ (1 + 3 * ℓ * ‖z‖⁻¹) * Bg.weight 1 κ M x := by
  have h1 := (position hℓ hz).1
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hw := weight_nonneg 1 κ M x
  rw [← mul_weight_succ 0, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hw
  calc ‖z‖⁻¹ * (1 + ‖latticePoint x‖) ≤ ‖z‖⁻¹ * (‖z‖ + 3 * ℓ) := by gcongr
    _ = _ := by field_simp

theorem inv_sq_mul_weight_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (κ M : ℝ) (x : Fin 2 → ℤ) {z : Plane}
    (hz : z ∈ openSquare (latticePoint x) (ℓ + 3)) (hx : 4 * (ℓ : ℝ) < ‖latticePoint x‖) :
    (‖z‖ ^ 2)⁻¹ * Bg.weight 0 κ M x ≤ 4 * Bg.weight 2 κ M x := by
  have h1 := (position hℓ hz).2.2 hx
  have h0 := norm_nonneg (latticePoint x)
  have hw := weight_nonneg 2 κ M x
  rw [← mul_weight_succ 0, ← mul_weight_succ 1, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hw
  have h2 : 0 < ‖z‖ := by linarith
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem differentiableAt_grad {σ K : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K) {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) {a : Plane} (ha : 4 * (ℓ : ℝ) < ‖a‖) {z : Plane}
    (hz : z ∈ openSquare a (ℓ + 3)) : z ≠ 0 ∧ 1 ≤ ‖z‖ ∧
      DifferentiableAt ℝ (∇ (yukawa (mass σ K))) z := by
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 := (position hℓ hz).2.2 ha
  have h2 : 1 ≤ ‖z‖ := by linarith
  have h3 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  exact ⟨h3, h2, Kernels.differentiableAt_gradient_yukawa (mass_pos hσ hK) h3⟩

/-- The second bound of Lemma 7.6 (i) for `γG`. -/
theorem exists_osc_free (hB : Flow.SpaceBasic.Stmt) : ∃ c : ℝ, 0 < c ∧ ∀ (σ K b : ℝ) (ℓ : ℕ)
    (x : Fin 2 → ℤ) (u : SourceSpace) (w : LocalSpace ℓ), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → 3 ≤ ℓ →
    0 ≤ b → b ≤ 2 → (∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) →
      w.fn y = b * yconv (mass σ K) u.fn (latticePoint x) y) →
    w.osc ≤ c * (ℓ : ℝ) ^ 4 * Bg.weight 1 (1 / 4) (K + ℓ) x * ‖u‖ := by
  obtain ⟨c, hc, h⟩ := exists_datum_osc hB
  obtain ⟨C, hC, hk⟩ := exists_kernel_le
  refine ⟨24 * C * c, by positivity, fun σ K b ℓ x u w hσ hK hℓ hb hb2 hw => ?_⟩
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hm := mass_pos hσ hK
  set W := Bg.weight 1 (1 / 4) (K + ℓ) x with hW
  have hW0 : 0 ≤ W := weight_nonneg _ _ _ _
  have hn := norm_nonneg u
  have h1 := h ℓ _ _ b 0 (6 * C * W) (18 * C * ℓ * W) (latticePoint x) 0 u w hm hm hℓ
    (by positivity) (by positivity) (fun z hz hz0 => ?_) (hw.mono fun y hy hy' => by simp [hy hy'])
  · simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero, sub_zero] at h1
    refine h1.trans ?_
    calc _ ≤ c * (24 * C * ℓ * W) * (ℓ : ℝ) ^ 3 * ‖u‖ := by
          gcongr
          have h0 : 0 ≤ C * W := by positivity
          nlinarith
      _ = _ := by ring
  · rw [zero_smul, add_zero, sub_zero, norm_smul, Real.norm_of_nonneg hb]
    have h2 := exp_le_weight hσ hK hℓ x hz
    have h3 := inv_mul_weight_le hℓ (1 / 4) (K + ℓ) x hz hz0
    calc _ ≤ 2 * (C * ‖z‖⁻¹ * (3 * Bg.weight 0 (1 / 4) (K + ℓ) x)) := by
          gcongr
          exact (hk σ K z hσ hK hz0).2.1.trans (by gcongr)
      _ = 6 * C * (‖z‖⁻¹ * Bg.weight 0 (1 / 4) (K + ℓ) x) := by ring
      _ ≤ 6 * C * ((1 + 3 * ℓ * ‖z‖⁻¹) * W) := by gcongr
      _ = _ := by ring

/-- (7.20) for `γG`: at a distance it gives linear functions, up to the second order. -/
theorem exists_linear_free (hB : Flow.SpaceBasic.Stmt) : ∃ c : ℝ, 0 < c ∧ ∀ (σ K b : ℝ) (ℓ : ℕ)
    (x : Fin 2 → ℤ) (u : SourceSpace) (w : LocalSpace ℓ), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → 3 ≤ ℓ →
    0 ≤ b → b ≤ 2 → 4 * (ℓ : ℝ) < ‖latticePoint x‖ → (∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) →
      w.fn y = b * yconv (mass σ K) u.fn (latticePoint x) y) →
    (w - u.integral • ∑ j, (b • ∇ (yukawa (mass σ K)) (latticePoint x)) j •
      LocalSpace.coord ℓ j).osc ≤ c * (ℓ : ℝ) ^ 4 * Bg.weight 2 (1 / 4) (K + ℓ) x * ‖u‖ := by
  obtain ⟨c, hc, h⟩ := exists_datum_osc hB
  obtain ⟨C, hC, hk⟩ := exists_kernel_le
  refine ⟨48 * C * c, by positivity, fun σ K b ℓ x u w hσ hK hℓ hb hb2 hx hw => ?_⟩
  have hm := mass_pos hσ hK
  set W := Bg.weight 2 (1 / 4) (K + ℓ) x with hW
  have hW0 : 0 ≤ W := weight_nonneg _ _ _ _
  have h1 := h ℓ _ _ b 0 (2 * (12 * C * W * (2 * ℓ))) 0 (latticePoint x)
    (b • ∇ (yukawa (mass σ K)) (latticePoint x)) u w hm hm hℓ
    (by positivity) le_rfl (fun z hz hz0 => ?_) (hw.mono fun y hy hy' => by simp [hy hy'])
  · exact h1.trans_eq (by ring)
  · rw [zero_smul, add_zero, ← smul_sub, norm_smul, Real.norm_of_nonneg hb, zero_mul, add_zero]
    have h2 := norm_sub_centre_le (F := ∇ (yukawa (mass σ K))) (B := 12 * C * W) hℓ
      (fun w hw => (differentiableAt_grad hσ hK hℓ hx hw).2.2) (fun w hw => ?_) hz
    · gcongr
    · have hw0 := (differentiableAt_grad hσ hK hℓ hx hw).1
      have h3 := inv_sq_mul_weight_le hℓ (1 / 4) (K + ℓ) x hw hx
      calc _ ≤ C * (‖w‖ ^ 2)⁻¹ * (3 * Bg.weight 0 (1 / 4) (K + ℓ) x) :=
            (hk σ K w hσ hK hw0).2.2.trans (by gcongr; exact exp_le_weight hσ hK hℓ x hw)
        _ = 3 * C * ((‖w‖ ^ 2)⁻¹ * Bg.weight 0 (1 / 4) (K + ℓ) x) := by ring
        _ ≤ 3 * C * (4 * W) := by gcongr
        _ = _ := by ring

theorem log_double_le {K K' : ℝ} (hK : 1 ≤ K) (h : K ≤ K') (h2 : K' ≤ 2 * K) :
    1 + Real.log K' ≤ 2 * (1 + Real.log K) := by
  have h1 := Real.log_le_log (by linarith) h2
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num), Real.log_nonneg hK]

/-- The first and the last bound of `Flow.FreeBond.Stmt` for the differences. -/
theorem exists_free_sub (hB : Flow.SpaceBasic.Stmt) : ∃ c : ℝ, 0 < c ∧ ∀ (σ K K' b b' : ℝ)
    (ℓ : ℕ) (x : Fin 2 → ℤ) (u : SourceSpace) (w : LocalSpace ℓ), σ ∈ Icc (1 / 2 : ℝ) 2 →
    1 ≤ K → K ≤ K' → K' ≤ 2 * K → 3 ≤ ℓ → 0 ≤ b → b ≤ 2 → |b' - b| ≤ 2 * (K ^ 2)⁻¹ →
    (∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) → w.fn y = b' * yconv (mass σ K') u.fn (latticePoint x) y +
      (-b) * yconv (mass σ K) u.fn (latticePoint x) y) →
    w.osc ≤ c * (ℓ : ℝ) ^ 4 * ((K ^ 2)⁻¹ * (1 + Real.log K) *
      ((1 + ‖latticePoint x‖) * Bg.weight 0 (1 / 4) (K' + ℓ) x)) * ‖u‖ ∧
    (4 * (ℓ : ℝ) < ‖latticePoint x‖ →
      (w - u.integral • ∑ j, (b' • ∇ (yukawa (mass σ K')) (latticePoint x) +
        (-b) • ∇ (yukawa (mass σ K)) (latticePoint x)) j • LocalSpace.coord ℓ j).osc ≤
      c * (ℓ : ℝ) ^ 4 * ((K ^ 2)⁻¹ * (1 + Real.log K) * Bg.weight 0 (1 / 4) (K' + ℓ) x) * ‖u‖) := by
  obtain ⟨c, hc, h⟩ := exists_datum_osc hB
  obtain ⟨C, hC, hk⟩ := exists_kernel_le
  obtain ⟨D, hD, hs⟩ := exists_kernel_sub_le
  refine ⟨(12 * C + 48 * D) * c, by positivity,
    fun σ K K' b b' ℓ x u w hσ hK hKK hK2 hℓ hb hb2 hbb hw => ?_⟩
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hK' := hK.trans hKK
  have hm := mass_pos hσ hK
  have hm' := mass_pos hσ hK'
  have hlog := log_double_le hK hKK hK2
  have hl0 := Real.log_nonneg hK
  have hl0' := Real.log_nonneg hK'
  set W := Bg.weight 0 (1 / 4) (K' + ℓ) x with hW
  have hW0 : 0 ≤ W := weight_nonneg _ _ _ _
  set d := (K ^ 2)⁻¹ with hd
  have hd0 : 0 < d := by positivity
  set N := 1 + ‖latticePoint x‖ with hN
  have hN1 : 1 ≤ N := by linarith [norm_nonneg (latticePoint x)]
  have hn := norm_nonneg u
  have e : ∀ z : Plane, b' • ∇ (yukawa (mass σ K')) z + (-b) • ∇ (yukawa (mass σ K)) z =
      (b' - b) • ∇ (yukawa (mass σ K')) z +
        b • (∇ (yukawa (mass σ K')) z - ∇ (yukawa (mass σ K)) z) := fun z => by module
  constructor
  · set Q := d * (1 + Real.log K) * (N * W) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have hdW : d * W ≤ Q := by
      calc d * W = d * 1 * (1 * W) := by ring
        _ ≤ _ := by rw [hQ]; gcongr; linarith
    have h1 := h ℓ _ _ b' (-b) (24 * D * ℓ * Q) (6 * C * Q) (latticePoint x) 0 u w hm' hm hℓ
      (by positivity) (by positivity) (fun z hz hz0 => ?_) hw
    · simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero, sub_zero] at h1
      refine h1.trans ?_
      calc _ ≤ c * ((12 * C + 48 * D) * ℓ * Q) * (ℓ : ℝ) ^ 3 * ‖u‖ := by
            gcongr
            have h0 : 0 ≤ C * Q := by positivity
            have h0' : 0 ≤ D * ℓ * Q := by positivity
            nlinarith
        _ = _ := by ring
    · rw [sub_zero, e]
      have h2 := exp_le_weight hσ hK' hℓ x hz
      have h3 := (position hℓ hz).2.1
      have g1 : ‖(b' - b) • ∇ (yukawa (mass σ K')) z‖ ≤ 6 * C * Q * ‖z‖⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc _ ≤ 2 * d * (C * ‖z‖⁻¹ * (3 * W)) :=
              mul_le_mul hbb ((hk σ K' z hσ hK' hz0).2.1.trans (by gcongr)) (norm_nonneg _)
                (by positivity)
          _ = 6 * C * (d * W) * ‖z‖⁻¹ := by ring
          _ ≤ _ := by gcongr
      have g2 : ‖b • (∇ (yukawa (mass σ K')) z - ∇ (yukawa (mass σ K)) z)‖ ≤
          24 * D * ℓ * Q := by
        rw [norm_smul, Real.norm_of_nonneg hb]
        calc _ ≤ 2 * (D * d * (2 * (1 + Real.log K)) * (2 * ℓ * N) * (3 * W)) :=
              mul_le_mul hb2 ((hs σ K K' z hσ hK hKK hz0).1.trans (by gcongr)) (norm_nonneg _)
                (by norm_num)
          _ = _ := by rw [hQ]; ring
      linarith [norm_add_le ((b' - b) • ∇ (yukawa (mass σ K')) z)
        (b • (∇ (yukawa (mass σ K')) z - ∇ (yukawa (mass σ K)) z))]
  · intro hx
    set Q := d * (1 + Real.log K) * W with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have hdW : d * W ≤ Q := by
      calc d * W = d * 1 * W := by ring
        _ ≤ _ := by rw [hQ]; gcongr; linarith
    have h1 := h ℓ _ _ b' (-b) ((6 * C + 24 * D) * Q * (2 * ℓ)) 0 (latticePoint x)
      (b' • ∇ (yukawa (mass σ K')) (latticePoint x) +
        (-b) • ∇ (yukawa (mass σ K)) (latticePoint x)) u w hm' hm hℓ
      (by positivity) le_rfl (fun z hz hz0 => ?_) hw
    · exact h1.trans_eq (by ring)
    · rw [zero_mul, add_zero, e, e]
      refine norm_sub_centre_le (F := fun z => (b' - b) • ∇ (yukawa (mass σ K')) z +
        b • (∇ (yukawa (mass σ K')) z - ∇ (yukawa (mass σ K)) z)) hℓ (fun w hw => ?_)
        (fun w hw => ?_) hz
      · have d1 := (differentiableAt_grad hσ hK' hℓ hx hw).2.2
        have d2 := (differentiableAt_grad hσ hK hℓ hx hw).2.2
        exact (d1.const_smul (b' - b)).add ((d1.sub d2).const_smul b)
      · obtain ⟨hw0, hw1, d1⟩ := differentiableAt_grad hσ hK' hℓ hx hw
        have d2 := (differentiableAt_grad hσ hK hℓ hx hw).2.2
        have h2 := exp_le_weight hσ hK' hℓ x hw
        have hi : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
        have hi2 : (‖w‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hw1)
        have h4 := (d1.hasFDerivAt.const_smul (b' - b)).add
          ((d1.sub d2).hasFDerivAt.const_smul b)
        have h5 : fderiv ℝ (fun z => (b' - b) • ∇ (yukawa (mass σ K')) z +
            b • (∇ (yukawa (mass σ K')) z - ∇ (yukawa (mass σ K)) z)) w = _ := h4.fderiv
        rw [h5]
        have g1 : ‖(b' - b) • fderiv ℝ (∇ (yukawa (mass σ K'))) w‖ ≤ 6 * C * Q := by
          rw [norm_smul, Real.norm_eq_abs]
          calc _ ≤ 2 * d * (C * 1 * (3 * W)) :=
                mul_le_mul hbb ((hk σ K' w hσ hK' hw0).2.2.trans (by gcongr)) (norm_nonneg _)
                  (by positivity)
            _ = 6 * C * (d * W) := by ring
            _ ≤ _ := by gcongr
        have g2 : ‖b • fderiv ℝ (∇ (yukawa (mass σ K')) - ∇ (yukawa (mass σ K))) w‖ ≤
            24 * D * Q := by
          rw [norm_smul, Real.norm_of_nonneg hb]
          calc _ ≤ 2 * (D * d * (2 * (1 + Real.log K)) * (1 + 1) * (3 * W)) :=
                mul_le_mul hb2 ((hs σ K K' w hσ hK hKK hw0).2.trans (by gcongr)) (norm_nonneg _)
                  (by norm_num)
            _ = _ := by rw [hQ]; ring
        exact (norm_add_le _ _).trans ((add_le_add g1 g2).trans_eq (by ring))

end PlanarDrift.FlowBonds
