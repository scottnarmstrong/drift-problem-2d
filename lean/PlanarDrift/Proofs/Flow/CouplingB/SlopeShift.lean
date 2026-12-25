module

public import PlanarDrift.Proofs.Flow.CouplingB.LatticeGreen
public import PlanarDrift.Proofs.Flow.CouplingB.Osc

/-! The derivative `∂_i G` of the kernel at a point `x` near a distant point `s` of `ℤ²`, in place
of `s` (Step 4 of Proposition 7.10, §7.6, Taylor's formula), at one length and for the difference
between two lengths `K ≤ K' ≤ 2K`. -/

public section

open MeasureTheory Set
open scoped Gradient

namespace PlanarDrift.CouplingB

open Kernels

theorem freeSlope_neg (σ K : ℝ) (i : Fin 2) (x : Plane) :
    freeSlope σ K i (-x) = -freeSlope σ K i x := by
  have h : (fun y => yukawa ((K ^ 2)⁻¹ / σ) (-y)) = yukawa ((K ^ 2)⁻¹ / σ) :=
    funext (yukawa_neg _)
  have h1 : fderiv ℝ (yukawa ((K ^ 2)⁻¹ / σ)) (-x) = -fderiv ℝ (yukawa ((K ^ 2)⁻¹ / σ)) x := by
    have h2 := (ContinuousLinearEquiv.neg ℝ (M := Plane)).comp_right_fderiv
      (f := yukawa ((K ^ 2)⁻¹ / σ)) (x := x)
    have h3 : yukawa ((K ^ 2)⁻¹ / σ) ∘ (ContinuousLinearEquiv.neg ℝ (M := Plane)) =
      yukawa ((K ^ 2)⁻¹ / σ) := h
    rw [h3] at h2
    ext v
    rw [h2]
    simp
  rw [freeSlope_eq, freeSlope_eq, gradient, gradient, h1, map_neg, PiLp.neg_apply, mul_neg]

/-- `1 + log⁺ ((√θ |x|)⁻¹) ≤ 3 (1 + log K)`. -/
private theorem one_add_posLog_le {t K r : ℝ} (hK : 1 ≤ K) (ht : 1 / 4 / K ≤ t) (hr : 1 ≤ r) :
    1 + Real.posLog (t * r)⁻¹ ≤ 3 * (1 + Real.log K) := by
  have hK0 : 0 < K := one_pos.trans_le hK
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1 : (t * r)⁻¹ ≤ 4 * K := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    calc (4 * K)⁻¹ = 1 / 4 / K * 1 := by field_simp
      _ ≤ _ := by gcongr
  have h2 : Real.log (t * r)⁻¹ ≤ Real.log 4 + Real.log K := by
    rw [← Real.log_mul (by norm_num) hK0.ne']
    exact Real.log_le_log (by positivity) h1
  have h3 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))
    push_cast; linarith
  have h4 : 0 ≤ Real.log K := Real.log_nonneg hK
  have h5 : Real.posLog (t * r)⁻¹ ≤ 2 + Real.log K := max_le (by linarith) (by linarith)
  linarith

/-- The slope at `s`, its change under a shift of at most `3ℓ`, and the same for the difference
between two lengths. -/
theorem exists_slope_shift : ∃ C : ℝ, 0 < C ∧ ∀ (σ K K' : ℝ) (ℓ : ℕ) (i : Fin 2) (s : Fin 2 → ℤ)
    (x : Plane), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → K' ≤ 2 * K → 1 ≤ ℓ →
    10 * (ℓ : ℝ) < ‖latticePoint s‖ → ‖x - latticePoint s‖ ≤ 3 * ℓ →
    |freeSlope σ K i (latticePoint s)| ≤ C * Bg.weight 1 (1 / 10) (K' + ℓ) s ∧
    |freeSlope σ K' i (latticePoint s)| ≤ C * Bg.weight 1 (1 / 10) (K' + ℓ) s ∧
    |freeSlope σ K i x - freeSlope σ K i (latticePoint s)| ≤
      C * ℓ * Bg.weight 2 (1 / 10) (K' + ℓ) s ∧
    |freeSlope σ K' i x - freeSlope σ K' i (latticePoint s)| ≤
      C * ℓ * Bg.weight 2 (1 / 10) (K' + ℓ) s ∧
    |freeSlope σ K' i (latticePoint s) - freeSlope σ K i (latticePoint s)| ≤
      C * (1 + Real.log K') * (K ^ 2)⁻¹ *
        ((1 + ‖latticePoint s‖) * Bg.weight 0 (1 / 10) (K' + ℓ) s) ∧
    |(freeSlope σ K' i x - freeSlope σ K i x) -
        (freeSlope σ K' i (latticePoint s) - freeSlope σ K i (latticePoint s))| ≤
      C * ℓ * (1 + Real.log K') * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) (K' + ℓ) s := by
  obtain ⟨C, hC, h⟩ := slope_facts
  refine ⟨96 * C, by positivity, fun σ K K' ℓ i s x hσ hK hKK hK2 hℓ hs hx => ?_⟩
  have hσ0 : 0 < σ := one_half_pos.trans_le hσ.1
  have hσ' : σ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hσ0 two_pos]; linarith only [hσ.1]
  have hK0 : 0 < K := one_pos.trans_le hK
  have hK0' : 0 < K' := hK0.trans_le hKK
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  set p := latticePoint s with hp
  have hp1 : 1 ≤ ‖p‖ := by linarith only [hs, hℓ']
  have hp0 : 0 < ‖p‖ := one_pos.trans_le hp1
  set a := (K' ^ 2)⁻¹ / σ with ha
  set b := (K ^ 2)⁻¹ / σ with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hab : a ≤ b := by rw [ha, hb]; gcongr
  have hba : b - a ≤ 2 * (K ^ 2)⁻¹ := by
    have h1 : b ≤ (K ^ 2)⁻¹ * 2 := by rw [hb, div_eq_mul_inv]; gcongr
    linarith only [h1, ha0]
  have hba0 : 0 ≤ b - a := sub_nonneg.2 hab
  have hlogK : 0 ≤ Real.log K' := Real.log_nonneg (hK.trans hKK)
  have hsq := half_le_sqrt hσ (hK.trans hKK)
  rw [← ha] at hsq
  have hsa : 1 / 4 / K' ≤ √a := le_trans (by gcongr; norm_num) hsq
  -- the bounds at the points of the segment
  have key : ∀ z : Plane, ‖p‖ / 2 ≤ ‖z‖ →
      z ≠ 0 ∧ 1 ≤ ‖z‖ ∧ Real.exp (-(√a * ‖z‖ / 2)) ≤ Bg.weight 0 (1 / 10) (K' + ℓ) s ∧
      (1 + Real.posLog (√a * ‖z‖)⁻¹) * Real.exp (-(√a * ‖z‖ / 2)) ≤
        3 * (1 + Real.log K') * Bg.weight 0 (1 / 10) (K' + ℓ) s := by
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := by linarith only [hz, hs, hℓ']
    have he : Real.exp (-(√a * ‖z‖ / 2)) ≤ Bg.weight 0 (1 / 10) (K' + ℓ) s := by
      rw [Bg.weight, pow_zero, div_one]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      calc 1 / 10 * ‖p‖ / (K' + ℓ) ≤ 1 / 8 * ‖p‖ / K' := by gcongr <;> norm_num
        _ = 1 / 2 / K' * (‖p‖ / 2) / 2 := by field_simp; norm_num
        _ ≤ _ := by gcongr
    refine ⟨norm_pos_iff.1 (one_pos.trans_le hz1), hz1, he, ?_⟩
    exact mul_le_mul (one_add_posLog_le (hK.trans hKK) hsa hz1) he (Real.exp_pos _).le
      (by positivity)
  have hw0 := weight_nonneg 0 (1 / 10) (K' + ℓ) s
  have w1 : ‖p‖⁻¹ * Bg.weight 0 (1 / 10) (K' + ℓ) s ≤ 2 * Bg.weight 1 (1 / 10) (K' + ℓ) s := by
    have e : Bg.weight 1 (1 / 10) (K' + ℓ) s =
        (1 + ‖p‖)⁻¹ * Bg.weight 0 (1 / 10) (K' + ℓ) s := by
      simp only [Bg.weight, pow_one, pow_zero, div_one, ← hp]; rw [div_eq_mul_inv, mul_comm]
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hw0
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ hp0]
    linarith only [hp1]
  have w2 : (‖p‖ ^ 2)⁻¹ * Bg.weight 0 (1 / 10) (K' + ℓ) s ≤
      4 * Bg.weight 2 (1 / 10) (K' + ℓ) s := by
    have e : Bg.weight 2 (1 / 10) (K' + ℓ) s =
        ((1 + ‖p‖) ^ 2)⁻¹ * Bg.weight 0 (1 / 10) (K' + ℓ) s := by
      simp only [Bg.weight, pow_zero, div_one, ← hp]; rw [div_eq_mul_inv, mul_comm]
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hw0
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    calc (1 + ‖p‖) ^ 2 ≤ (2 * ‖p‖) ^ 2 := by gcongr; linarith only [hp1]
      _ = ‖p‖ ^ 2 * 4 := by ring
  have hseg : ∀ z ∈ segment ℝ p x, ‖p‖ / 2 ≤ ‖z‖ := by
    intro z hz
    have h0 : segment ℝ p x ⊆ Metric.closedBall p (3 * ℓ) :=
      (convex_closedBall p _).segment_subset (Metric.mem_closedBall_self (by positivity))
        (by rwa [Metric.mem_closedBall, dist_eq_norm])
    have h1 : ‖z - p‖ ≤ 3 * ℓ := by simpa [dist_eq_norm] using h0 hz
    have := norm_sub_norm_le p z
    rw [norm_sub_rev] at this
    linarith only [this, h1, hp, hs]
  -- the mean value theorem for the gradient
  have mv : ∀ (F : Plane → Plane) (B : ℝ), (∀ z ∈ segment ℝ p x, DifferentiableAt ℝ F z) →
      (∀ z ∈ segment ℝ p x, ‖fderiv ℝ F z‖ ≤ B) → |σ⁻¹ * (F x) i - σ⁻¹ * (F p) i| ≤
        2 * (B * (3 * ℓ)) := by
    intro F B hd hB
    have h1 := (convex_segment p x).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hd hB
      (left_mem_segment ℝ p x) (right_mem_segment ℝ p x)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p (left_mem_segment ℝ p x))
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hσ0)]
    refine mul_le_mul hσ' ?_ (abs_nonneg _) zero_le_two
    calc |(F x) i - (F p) i| = ‖(F x - F p) i‖ := rfl
      _ ≤ ‖F x - F p‖ := PiLp.norm_apply_le _ i
      _ ≤ B * ‖x - p‖ := h1
      _ ≤ _ := by gcongr
  have pt : ∀ (v : Plane) (B : ℝ), ‖v‖ ≤ B → |σ⁻¹ * v i| ≤ 2 * B := by
    intro v B hB
    rw [abs_mul, abs_of_pos (inv_pos.2 hσ0)]
    exact mul_le_mul hσ' ((PiLp.norm_apply_le v i).trans hB) (abs_nonneg _) zero_le_two
  have hd2 : ∀ z ∈ segment ℝ p x, C / ‖z‖ ^ 2 * Real.exp (-(√a * ‖z‖ / 2)) ≤
      16 * C * Bg.weight 2 (1 / 10) (K' + ℓ) s := by
    intro z hz
    obtain ⟨-, k2, k3, -⟩ := key z (hseg z hz)
    have hz0 : 0 < ‖z‖ := one_pos.trans_le k2
    have k5 : (‖z‖ ^ 2)⁻¹ ≤ 4 * (‖p‖ ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      calc ‖p‖ ^ 2 ≤ (2 * ‖z‖) ^ 2 := by gcongr; linarith only [hseg z hz]
        _ = ‖z‖ ^ 2 * 4 := by ring
    calc _ ≤ C * (4 * (‖p‖ ^ 2)⁻¹) * Bg.weight 0 (1 / 10) (K' + ℓ) s := by
          rw [div_eq_mul_inv]
          exact mul_le_mul (mul_le_mul_of_nonneg_left k5 hC.le) k3 (Real.exp_pos _).le
            (by positivity)
      _ = 4 * C * ((‖p‖ ^ 2)⁻¹ * Bg.weight 0 (1 / 10) (K' + ℓ) s) := by ring
      _ ≤ 4 * C * (4 * Bg.weight 2 (1 / 10) (K' + ℓ) s) :=
          mul_le_mul_of_nonneg_left w2 (by positivity)
      _ = _ := by ring
  obtain ⟨p1, p2, p3, p4⟩ := key p (half_le_self (norm_nonneg _))
  obtain ⟨f1, f2, -, -, f5, -⟩ := h a b p ha0 hab p1
  have hW1 := weight_nonneg 1 (1 / 10) (K' + ℓ) s
  have hW2 := weight_nonneg 2 (1 / 10) (K' + ℓ) s
  have hq : C / ‖p‖ * Real.exp (-(√a * ‖p‖ / 2)) ≤ 2 * C * Bg.weight 1 (1 / 10) (K' + ℓ) s := by
    calc _ ≤ C * (‖p‖⁻¹ * Bg.weight 0 (1 / 10) (K' + ℓ) s) := by
          rw [div_eq_mul_inv, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left p3 (inv_nonneg.2 (norm_nonneg _))) hC.le
      _ ≤ C * (2 * Bg.weight 1 (1 / 10) (K' + ℓ) s) := mul_le_mul_of_nonneg_left w1 hC.le
      _ = _ := by ring
  simp only [freeSlope_eq, ← ha, ← hb]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (pt _ _ (f2.trans hq)).trans ?_
    linarith only [mul_nonneg hC.le hW1]
  · refine (pt _ _ (f1.trans hq)).trans ?_
    linarith only [mul_nonneg hC.le hW1]
  · refine (mv (∇ (yukawa b)) _ (fun z hz => differentiableAt_gradient_yukawa hb0
      (key z (hseg z hz)).1) (fun z hz => ((h a b z ha0 hab (key z (hseg z hz)).1).2.2.2.1).trans
      (hd2 z hz))).trans_eq ?_
    ring
  · refine (mv (∇ (yukawa a)) _ (fun z hz => differentiableAt_gradient_yukawa ha0
      (key z (hseg z hz)).1) (fun z hz => ((h a b z ha0 hab (key z (hseg z hz)).1).2.2.1).trans
      (hd2 z hz))).trans_eq ?_
    ring
  · rw [← mul_sub]
    have f6 := pt (∇ (yukawa a) p - ∇ (yukawa b) p) _ f5
    calc _ ≤ _ := f6
      _ ≤ 2 * (C * (2 * (K ^ 2)⁻¹) * (1 + ‖p‖) *
          (3 * (1 + Real.log K') * Bg.weight 0 (1 / 10) (K' + ℓ) s)) := by
          have hwn : 0 ≤ (1 + Real.posLog (√a * ‖p‖)⁻¹) * Real.exp (-(√a * ‖p‖ / 2)) :=
            mul_nonneg (add_nonneg zero_le_one Real.posLog_nonneg) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
            (mul_le_mul_of_nonneg_left hba hC.le) (le_add_of_nonneg_left zero_le_one)
            (norm_nonneg _) (by positivity)) p4 hwn (by positivity)) zero_le_two
      _ = 12 * (C * (1 + Real.log K') * (K ^ 2)⁻¹ *
          ((1 + ‖p‖) * Bg.weight 0 (1 / 10) (K' + ℓ) s)) := by ring
      _ ≤ 96 * (C * (1 + Real.log K') * (K ^ 2)⁻¹ *
          ((1 + ‖p‖) * Bg.weight 0 (1 / 10) (K' + ℓ) s)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  · have f7 := mv (fun z => ∇ (yukawa a) z - ∇ (yukawa b) z)
      (C * (2 * (K ^ 2)⁻¹) * (3 * (1 + Real.log K') * Bg.weight 0 (1 / 10) (K' + ℓ) s))
      (fun z hz => (differentiableAt_gradient_yukawa ha0 (key z (hseg z hz)).1).sub
        (differentiableAt_gradient_yukawa hb0 (key z (hseg z hz)).1)) (fun z hz => by
        obtain ⟨k1, -, -, k4⟩ := key z (hseg z hz)
        rw [fderiv_fun_sub (differentiableAt_gradient_yukawa ha0 k1)
          (differentiableAt_gradient_yukawa hb0 k1)]
        have hwn : 0 ≤ (1 + Real.posLog (√a * ‖z‖)⁻¹) * Real.exp (-(√a * ‖z‖ / 2)) :=
          mul_nonneg (add_nonneg zero_le_one Real.posLog_nonneg) (Real.exp_pos _).le
        exact (h a b z ha0 hab k1).2.2.2.2.2.trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hba hC.le) k4 hwn (by positivity)))
    simp only [PiLp.sub_apply] at f7
    calc _ = _ := by congr 1; ring
      _ ≤ _ := f7
      _ = 36 * (C * ℓ * (1 + Real.log K') * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) (K' + ℓ) s) := by ring
      _ ≤ 96 * (C * ℓ * (1 + Real.log K') * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) (K' + ℓ) s) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring

end PlanarDrift.CouplingB
