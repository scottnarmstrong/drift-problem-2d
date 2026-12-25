module

public import PlanarDrift.Defs.FlowChain
public import PlanarDrift.Proofs.Flow.Bonds.KernelBounds

/-! The slope `∂_j G` of the kernel of the free bond, §7.6: the differences of its values at
two points, at one length and for the difference between `K` and `K' ∈ [K, 2K]`. The slope is set to
zero near the origin. These are the bounds which the subtraction in `docs/mean-resolvent.md`
(last row of the table) needs. -/

public section

open MeasureTheory Set
open scoped Gradient
open PlanarDrift.FlowSeries (latticePoint_sub)

namespace PlanarDrift.FlowMeanDot

open FlowBonds

theorem slope_eq (σ K : ℝ) (j : Fin 2) (x : Plane) :
    freeSlope σ K j x = σ⁻¹ * (∇ (yukawa (mass σ K)) x) j := by
  have h : fderiv ℝ (fun y => σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) y) x =
      σ⁻¹ • fderiv ℝ (yukawa ((K ^ 2)⁻¹ / σ)) x :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := yukawa ((K ^ 2)⁻¹ / σ)) σ⁻¹) x
  rw [freeSlope, gradient, h, map_smul]
  rfl

theorem slope_neg (σ K : ℝ) (j : Fin 2) (x : Plane) :
    freeSlope σ K j (-x) = -freeSlope σ K j x := by
  rw [slope_eq, slope_eq, gradient_even (Kernels.yukawa_neg _), PiLp.neg_apply, mul_neg]

/-- The mean value theorem for a field at the points `z` and `z + h`, `|h| ≤ |z|/2`. -/
private theorem mean_value {F : Plane → Plane} {z h : Plane} {B : ℝ}
    (hh : ‖h‖ ≤ ‖z‖ / 2) (hd : ∀ w, ‖z‖ / 2 ≤ ‖w‖ → DifferentiableAt ℝ F w)
    (hB : ∀ w, ‖z‖ / 2 ≤ ‖w‖ → ‖fderiv ℝ F w‖ ≤ B) : ‖F (z + h) - F z‖ ≤ B * ‖h‖ := by
  have hs : ∀ w ∈ segment ℝ z (z + h), ‖z‖ / 2 ≤ ‖w‖ := by
    intro w hw
    have h0 : segment ℝ z (z + h) ⊆ Metric.closedBall z ‖h‖ :=
      (convex_closedBall z _).segment_subset (Metric.mem_closedBall_self (norm_nonneg h))
        (by simp [Metric.mem_closedBall, dist_eq_norm])
    have h1 : ‖w - z‖ ≤ ‖h‖ := by simpa [dist_eq_norm] using h0 hw
    have := norm_sub_norm_le z w
    rw [norm_sub_rev] at this
    linarith
  have h1 := (convex_segment z (z + h)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun w hw => hd w (hs w hw)) (fun w hw => hB w (hs w hw))
    (left_mem_segment ℝ z (z + h)) (right_mem_segment ℝ z (z + h))
  simpa using h1

private theorem abs_part_le {σ B : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) {v : Plane} (hv : ‖v‖ ≤ B)
    (j : Fin 2) : |σ⁻¹ * v j| ≤ 2 * B := by
  have h0 : 0 < σ := by linarith [hσ.1]
  have h1 : σ⁻¹ ≤ 2 := by rw [inv_le_comm₀ h0 two_pos]; linarith [hσ.1]
  rw [abs_mul, abs_of_pos (inv_pos.2 h0)]
  exact mul_le_mul h1 ((PiLp.norm_apply_le v j).trans hv) (abs_nonneg _) zero_le_two

/-- The bounds of the slope at one length and of the difference between two lengths. -/
theorem exists_slope : ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ K K' : ℝ) (j : Fin 2) (z h : Plane),
    σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → 2 ≤ ‖z‖ →
    |freeSlope σ K j z| ≤ C * ‖z‖⁻¹ ∧
    |freeSlope σ K' j z - freeSlope σ K j z| ≤
      C * (1 + Real.log K') * (K ^ 2)⁻¹ * (1 + ‖z‖) ∧
    (‖h‖ ≤ ‖z‖ / 2 →
      |freeSlope σ K j (z + h) - freeSlope σ K j z| ≤ C * ((‖z‖ ^ 2)⁻¹ * ‖h‖) ∧
      |(freeSlope σ K' j (z + h) - freeSlope σ K j (z + h)) -
        (freeSlope σ K' j z - freeSlope σ K j z)| ≤ C * (1 + Real.log K') * (K ^ 2)⁻¹ * ‖h‖) := by
  obtain ⟨C₁, h1, H1⟩ := exists_kernel_le
  obtain ⟨C₂, h2, H2⟩ := exists_kernel_sub_le
  refine ⟨8 * C₁ + 4 * C₂, by linarith, fun σ K K' j z h hσ hK hKK hz => ?_⟩
  have hK0 : 0 < K := by linarith
  have hl : 0 ≤ Real.log K' := Real.log_nonneg (by linarith)
  have hz0 : 0 < ‖z‖ := by linarith
  have hm := mass_pos hσ hK
  have hm' := mass_pos hσ (hK.trans hKK)
  have hp : ∀ t : ℝ, 0 ≤ t → Real.exp (-(t / 2)) ≤ 1 := fun t ht =>
    Real.exp_le_one_iff.2 (by linarith)
  have hq : 0 ≤ (1 + Real.log K') * (K ^ 2)⁻¹ := by positivity
  have ne : ∀ w : Plane, ‖z‖ / 2 ≤ ‖w‖ → w ≠ 0 := fun w hw => norm_pos_iff.1 (by linarith)
  simp only [slope_eq]
  refine ⟨?_, ?_, fun hh => ⟨?_, ?_⟩⟩
  · refine (abs_part_le hσ ((H1 σ K z hσ hK (norm_pos_iff.1 hz0)).2.1.trans
      (mul_le_of_le_one_right (by positivity) (hp _ (by positivity)))) j).trans ?_
    have : 0 < ‖z‖⁻¹ := by positivity
    nlinarith
  · rw [← mul_sub]
    refine (abs_part_le hσ ((H2 σ K K' z hσ hK hKK (norm_pos_iff.1 hz0)).1.trans
      (mul_le_of_le_one_right (by positivity) (hp _ (by positivity)))) j).trans ?_
    have : 0 ≤ (1 + Real.log K') * (K ^ 2)⁻¹ * (1 + ‖z‖) := by positivity
    nlinarith
  · rw [← mul_sub]
    refine (abs_part_le hσ (mean_value (B := C₁ * (4 * (‖z‖ ^ 2)⁻¹)) hh
      (fun w hw => Kernels.differentiableAt_gradient_yukawa hm (ne w hw)) fun w hw => ?_)
      j).trans ?_
    · refine ((H1 σ K w hσ hK (ne w hw)).2.2.trans
        (mul_le_of_le_one_right (by positivity) (hp _ (by positivity)))).trans ?_
      gcongr
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by nlinarith)]
      nlinarith
    · have : 0 ≤ (‖z‖ ^ 2)⁻¹ * ‖h‖ := by positivity
      nlinarith
  · have e : ∀ a b c d : ℝ, (σ⁻¹ * a - σ⁻¹ * b) - (σ⁻¹ * c - σ⁻¹ * d) =
        σ⁻¹ * ((a - b) - (c - d)) := fun a b c d => by ring
    rw [e]
    refine (abs_part_le hσ (mean_value
      (F := fun w => ∇ (yukawa (mass σ K')) w - ∇ (yukawa (mass σ K)) w)
      (B := C₂ * (K ^ 2)⁻¹ * (1 + Real.log K') * 2) hh
      (fun w hw => (Kernels.differentiableAt_gradient_yukawa hm' (ne w hw)).sub
        (Kernels.differentiableAt_gradient_yukawa hm (ne w hw))) fun w hw => ?_) j).trans ?_
    · refine ((H2 σ K K' w hσ hK hKK (ne w hw)).2.trans
        (mul_le_of_le_one_right (by positivity) (hp _ (by positivity)))).trans ?_
      gcongr
      have : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    · have : 0 ≤ (1 + Real.log K') * (K ^ 2)⁻¹ * ‖h‖ := by positivity
      nlinarith

/-! ### The slope away from the origin -/

/-- The value of `f` at a point of `ℤ²` with `|x| > 4ℓ`, and zero at the other points. -/
@[expose] noncomputable def far (ℓ : ℕ) (f : Plane → ℝ) (x : Fin 2 → ℤ) : ℝ :=
  open Classical in if 4 * (ℓ : ℝ) < ‖latticePoint x‖ then f (latticePoint x) else 0

theorem far_pos {ℓ : ℕ} {f : Plane → ℝ} {x : Fin 2 → ℤ} (h : 4 * (ℓ : ℝ) < ‖latticePoint x‖) :
    far ℓ f x = f (latticePoint x) := ite_eq_left h

theorem far_neg {ℓ : ℕ} {f : Plane → ℝ} {x : Fin 2 → ℤ} (h : ¬4 * (ℓ : ℝ) < ‖latticePoint x‖) :
    far ℓ f x = 0 := ite_eq_right h

theorem far_odd {ℓ : ℕ} {f : Plane → ℝ} (hf : ∀ x, f (-x) = -f x) (x : Fin 2 → ℤ) :
    far ℓ f (-x) = -far ℓ f x := by
  by_cases h : 4 * (ℓ : ℝ) < ‖latticePoint x‖
  · rw [far_pos h, far_pos (by rwa [latticePoint_neg, norm_neg]), latticePoint_neg, hf]
  · rw [far_neg h, far_neg (by rwa [latticePoint_neg, norm_neg]), neg_zero]

/-- The points `x - y` and `-y`. -/
private theorem points (x y : Fin 2 → ℤ) :
    latticePoint (x - y) = latticePoint (-y) + latticePoint x ∧
      ‖latticePoint (-y)‖ = ‖latticePoint y‖ ∧
      ‖latticePoint (x - y)‖ ≤ ‖latticePoint y‖ + ‖latticePoint x‖ ∧
      ‖latticePoint y‖ ≤ ‖latticePoint (x - y)‖ + ‖latticePoint x‖ := by
  have h1 : latticePoint (x - y) = latticePoint (-y) + latticePoint x := by
    rw [latticePoint_neg, latticePoint_sub]; abel
  have h2 : ‖latticePoint (-y)‖ = ‖latticePoint y‖ := by rw [latticePoint_neg, norm_neg]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, ← h2]; exact norm_add_le _ _
  · have h3 := norm_sub_le (latticePoint x) (latticePoint (x - y))
    rwa [latticePoint_sub, sub_sub_cancel, ← latticePoint_sub, add_comm] at h3

/-- The subtraction for a kernel which decays like `|z|⁻¹`. -/
theorem far_sub_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {f : Plane → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ z, 2 ≤ ‖z‖ → |f z| ≤ C * ‖z‖⁻¹)
    (h2 : ∀ z h, 2 ≤ ‖z‖ → ‖h‖ ≤ ‖z‖ / 2 → |f (z + h) - f z| ≤ C * ((‖z‖ ^ 2)⁻¹ * ‖h‖))
    (x y : Fin 2 → ℤ) : |far ℓ f (x - y) - far ℓ f (-y)| ≤
      20 * C * ℓ * (1 + ‖latticePoint x‖) *
        ((1 + ‖latticePoint (x - y)‖)⁻¹ * (1 + ‖latticePoint y‖)⁻¹) := by
  obtain ⟨e1, e2, e3, e4⟩ := points x y
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  set p := ‖latticePoint (x - y)‖ with hp
  set q := ‖latticePoint y‖ with hq
  set r := ‖latticePoint x‖ with hr
  have hp0 : 0 ≤ p := norm_nonneg _
  have hq0 : 0 ≤ q := norm_nonneg _
  have hr0 : 0 ≤ r := norm_nonneg _
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hCr : 0 ≤ C * r := by positivity
  have hCl : 0 ≤ C * ℓ := by positivity
  have hClr : 0 ≤ C * ℓ * r := by positivity
  have one_side : ∀ (t s : ℝ) (z : Plane), 0 ≤ s → s ≤ 4 * ℓ → 4 * ℓ < t → ‖z‖ = t →
      |f z| * ((1 + s) * (1 + t)) ≤ 20 * C * ℓ * (1 + r) := by
    intro t s z hs0 hs ht hz
    have ht0 : 0 < t := by linarith
    calc |f z| * ((1 + s) * (1 + t)) ≤ C * t⁻¹ * ((5 * ℓ) * (2 * t)) := by
          have := h1 z (by linarith)
          rw [hz] at this
          gcongr <;> linarith
      _ = 10 * (C * ℓ) := by field_simp; ring
      _ ≤ _ := by nlinarith
  by_cases a : 4 * (ℓ : ℝ) < p <;> by_cases b : 4 * (ℓ : ℝ) < q
  · rw [far_pos a, far_pos (by rwa [e2])]
    have hp1 : 0 < p := by linarith
    have hq1 : 0 < q := by linarith
    have big : ∀ X : ℝ, 0 ≤ X → X * ((1 + p) * (1 + q)) ≤ X * (4 * (p * q)) := fun X hX =>
      mul_le_mul_of_nonneg_left (by nlinarith) hX
    refine (big _ (abs_nonneg _)).trans ?_
    by_cases c : r ≤ q / 2
    · have h3 := h2 (latticePoint (-y)) (latticePoint x) (by rw [e2]; linarith) (by rwa [e2])
      rw [e2, ← e1] at h3
      calc _ ≤ C * ((q ^ 2)⁻¹ * r) * (4 * (2 * q * q)) := by gcongr; linarith
        _ = 8 * (C * r) := by field_simp; ring
        _ ≤ _ := by nlinarith
    · rw [not_le] at c
      have h3 := h1 (latticePoint (x - y)) (by linarith)
      have h4 := h1 (latticePoint (-y)) (by rw [e2]; linarith)
      rw [e2] at h4
      calc _ ≤ (C * p⁻¹ + C * q⁻¹) * (4 * (p * q)) := by
            gcongr; exact (abs_sub _ _).trans (add_le_add h3 h4)
        _ = 4 * (C * (p + q)) := by field_simp; ring
        _ ≤ 4 * (C * (5 * r)) := by gcongr; linarith
        _ ≤ _ := by nlinarith
  · rw [far_pos a, far_neg (by rwa [e2]), sub_zero, mul_comm (1 + p)]
    exact one_side p q _ hq0 (not_lt.1 b) a rfl
  · rw [far_neg a, far_pos (by rwa [e2]), zero_sub, abs_neg]
    exact one_side q p _ hp0 (not_lt.1 a) b e2
  · rw [far_neg a, far_neg (by rwa [e2])]
    simp only [sub_zero, abs_zero, zero_mul]
    positivity

/-- The subtraction for the difference of two kernels. -/
theorem far_sub_le' {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {f : Plane → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ z, 2 ≤ ‖z‖ → |f z| ≤ C * (1 + ‖z‖))
    (h2 : ∀ z h, 2 ≤ ‖z‖ → ‖h‖ ≤ ‖z‖ / 2 → |f (z + h) - f z| ≤ C * ‖h‖)
    (x y : Fin 2 → ℤ) : |far ℓ f (x - y) - far ℓ f (-y)| ≤
      20 * C * ℓ * (1 + ‖latticePoint x‖) := by
  obtain ⟨e1, e2, e3, e4⟩ := points x y
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  set p := ‖latticePoint (x - y)‖ with hp
  set q := ‖latticePoint y‖ with hq
  set r := ‖latticePoint x‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have key : ∀ t : ℝ, t ≤ 20 * ℓ * (1 + r) → C * t ≤ 20 * C * ℓ * (1 + r) := fun t ht =>
    (mul_le_mul_of_nonneg_left ht hC).trans_eq (by ring)
  by_cases a : 4 * (ℓ : ℝ) < p <;> by_cases b : 4 * (ℓ : ℝ) < q
  · rw [far_pos a, far_pos (by rwa [e2])]
    by_cases c : r ≤ q / 2
    · have h3 := h2 (latticePoint (-y)) (latticePoint x) (by rw [e2]; linarith) (by rwa [e2])
      rw [← e1] at h3
      exact h3.trans (key _ (by nlinarith))
    · rw [not_le] at c
      have h3 := h1 (latticePoint (x - y)) (by linarith)
      have h4 := h1 (latticePoint (-y)) (by rw [e2]; linarith)
      rw [e2] at h4
      refine ((abs_sub _ _).trans (add_le_add h3 h4)).trans ?_
      rw [← mul_add]
      exact key _ (by nlinarith)
  · rw [far_pos a, far_neg (by rwa [e2]), sub_zero]
    exact (h1 _ (by linarith)).trans (key _ (by nlinarith))
  · rw [far_neg a, far_pos (by rwa [e2]), zero_sub, abs_neg]
    refine (h1 _ (by rw [e2]; linarith)).trans (key _ ?_)
    rw [e2]; nlinarith
  · rw [far_neg a, far_neg (by rwa [e2])]
    simp only [sub_zero, abs_zero]
    positivity

end PlanarDrift.FlowMeanDot
