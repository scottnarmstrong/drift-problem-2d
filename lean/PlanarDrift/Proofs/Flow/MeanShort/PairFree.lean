module

public import PlanarDrift.Proofs.Flow.MeanShort.Pair
public import PlanarDrift.Proofs.Flow.MeanShort.Field
public import PlanarDrift.Proofs.Flow.Clusters.Weights

/-! The free bonds at two lengths have the bounds `Pair` (`docs/mean-resolvent.md`, second
part, "Kernel", "Sources" and "Bonds at a distance"; §7.3, §7.6). -/

public section

open MeasureTheory Set
open scoped Gradient
open PlanarDrift.FlowSeries (latticePoint_sub)

namespace PlanarDrift.FlowMeanShort

open FlowBonds FlowMeanDot

/-- The change of a function which is zero near the origin, for a bounded shift. -/
theorem far_shift {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {f : Plane → ℝ} {P S : ℝ} {n : ℕ} (hP : 0 ≤ P)
    (hS : 0 ≤ S) (h1 : ∀ a, 4 * (ℓ : ℝ) < ‖a‖ → ‖a‖ ≤ 6 * ℓ → |f a| ≤ P)
    (h2 : ∀ a k, 4 * (ℓ : ℝ) < ‖a‖ → ‖k‖ ≤ 2 * ℓ → |f (a + k) - f a| ≤ S * (1 + ‖a‖)⁻¹ ^ n)
    {x : Fin 2 → ℤ} (hx : ‖x‖ ≤ ℓ) (y : Fin 2 → ℤ) :
    |far ℓ f (x - y) - far ℓ f (-y)| ≤ (S + P * (7 * ℓ) ^ n) * (size y)⁻¹ ^ n := by
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hx' : ‖latticePoint x‖ ≤ 2 * ℓ := (FlowDiff.norm_lattice_le x).trans (by linarith)
  have e1 : latticePoint (x - y) = latticePoint (-y) + latticePoint x := by
    rw [latticePoint_neg, latticePoint_sub]; abel
  have e2 : ‖latticePoint (-y)‖ = ‖latticePoint y‖ := by rw [latticePoint_neg, norm_neg]
  have t1 := norm_add_le (latticePoint (-y)) (latticePoint x)
  have t2 := norm_sub_le (latticePoint (x - y)) (latticePoint x)
  rw [show latticePoint (x - y) - latticePoint x = latticePoint (-y) by rw [e1]; abel] at t2
  rw [← e1] at t1
  have hs := (inv_size y).1.le
  -- if one of the points is near the origin
  have near : ‖latticePoint y‖ ≤ 6 * ℓ → P ≤ (S + P * (7 * ℓ) ^ n) * (size y)⁻¹ ^ n := fun hy => by
    have h3 : 1 ≤ 7 * ℓ * (size y)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (size_pos y)]
      unfold size; linarith
    calc P ≤ P * (7 * ℓ * (size y)⁻¹) ^ n := le_mul_of_one_le_right hP (one_le_pow₀ h3)
      _ = (0 + P * (7 * ℓ) ^ n) * (size y)⁻¹ ^ n := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  by_cases a : 4 * (ℓ : ℝ) < ‖latticePoint (x - y)‖ <;>
    by_cases b : 4 * (ℓ : ℝ) < ‖latticePoint (-y)‖
  · rw [far_pos a, far_pos b, e1]
    refine (h2 _ _ b hx').trans ?_
    rw [e2]
    change S * (size y)⁻¹ ^ n ≤ _
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · rw [far_pos a, far_neg b, sub_zero]
    exact (h1 _ a (by linarith)).trans (near (by linarith))
  · rw [far_neg a, far_pos b, zero_sub, abs_neg]
    exact (h1 _ b (by linarith)).trans (near (by linarith))
  · rw [far_neg a, far_neg b, sub_zero, abs_zero]
    positivity

theorem far_sub {ℓ : ℕ} (f g : Plane → ℝ) (x : Fin 2 → ℤ) :
    far ℓ f x - far ℓ g x = far ℓ (fun p => f p - g p) x := by
  by_cases h : 4 * (ℓ : ℝ) < ‖latticePoint x‖
  · rw [far_pos h, far_pos h, far_pos h]
  · rw [far_neg h, far_neg h, far_neg h, sub_zero]

/-- The coefficients of the first order of the free bond. -/
@[expose] noncomputable def slo (σ K : ℝ) (ℓ : ℕ) (z : Fin 2 → ℤ) (j : Fin 2) : ℝ :=
  far ℓ (fun p => (1 - (K ^ 2)⁻¹) * freeSlope σ K j p) z

/-- The coefficients of the second order of the free bond, for a source with integral zero. -/
@[expose] noncomputable def sect (σ K : ℝ) (ℓ : ℕ) (z : Fin 2 → ℤ) (q : SourceSpace)
    (j : Fin 2) : ℝ :=
  far ℓ (fun p => (((1 - (K ^ 2)⁻¹) * σ⁻¹) • sec (mass σ K) q p) j) z

/-- The bounds of the slopes near a point of `ℤ²`, with the exponential decay. -/
theorem exists_slope_weight : ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ K K' : ℝ) (ℓ : ℕ) (j : Fin 2)
    (z : Fin 2 → ℤ), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → 3 ≤ ℓ →
    4 * (ℓ : ℝ) < ‖latticePoint z‖ →
    |freeSlope σ K j (latticePoint z)| ≤ C * Bg.weight 1 (1 / 4) (K' + ℓ) z ∧
    |freeSlope σ K' j (latticePoint z) - freeSlope σ K j (latticePoint z)| ≤
      C * (1 + Real.log K') * (K ^ 2)⁻¹ * (size z * Bg.weight 0 (1 / 4) (K' + ℓ) z) := by
  obtain ⟨C₁, h1, H1⟩ := exists_kernel_le
  obtain ⟨C₂, h2, H2⟩ := exists_kernel_sub_le
  refine ⟨12 * C₁ + 6 * C₂, by linarith, fun σ K K' ℓ j z hσ hK hKK hℓ hz => ?_⟩
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hK' := hK.trans hKK
  have hl := Real.log_nonneg hK'
  have hz0 : latticePoint z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hm : latticePoint z ∈ openSquare (latticePoint z) (ℓ + 3) := fun i => by
    simp only [sub_self, abs_zero]; positivity
  have hs0 : 0 < σ := by linarith [hσ.1]
  have hs : σ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hs0 two_pos]; linarith [hσ.1]
  have w0 := weight_nonneg 0 (1 / 4) (K' + ℓ) z
  have w1 := weight_nonneg 1 (1 / 4) (K' + ℓ) z
  have part : ∀ {v : Plane} {B : ℝ}, ‖v‖ ≤ B → |σ⁻¹ * v j| ≤ 2 * B := fun {v B} hv => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hs0)]
    exact mul_le_mul hs ((PiLp.norm_apply_le v j).trans hv) (abs_nonneg _) zero_le_two
  have e1 := exp_le_weight hσ hK hℓ z hm
  have e2 := exp_le_weight hσ hK' hℓ z hm
  have e3 := weight_free_le hK hKK ℓ 0 z
  have hn : 0 < ‖latticePoint z‖ := by linarith
  simp only [slope_eq]
  constructor
  · refine (part ((H1 σ K _ hσ hK hz0).2.1.trans (mul_le_mul_of_nonneg_left
      (e1.trans (mul_le_mul_of_nonneg_left e3 (by norm_num))) (by positivity)))).trans ?_
    have h3 : ‖latticePoint z‖⁻¹ * size z ≤ 2 := by
      rw [inv_mul_le_iff₀ hn]; unfold size; linarith
    rw [← size_mul_weight 0]
    calc _ = 6 * C₁ * (‖latticePoint z‖⁻¹ * size z) * Bg.weight 1 (1 / 4) (K' + ℓ) z := by ring
      _ ≤ 6 * C₁ * 2 * Bg.weight 1 (1 / 4) (K' + ℓ) z := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) w1
  · rw [← mul_sub]
    refine (part (v := ∇ (yukawa (mass σ K')) (latticePoint z) -
      ∇ (yukawa (mass σ K)) (latticePoint z)) ((H2 σ K K' _ hσ hK hKK hz0).1.trans
      (mul_le_mul_of_nonneg_left e2 (by positivity)))).trans ?_
    have := (size_pos z).le
    calc _ = 6 * C₂ * ((1 + Real.log K') * (K ^ 2)⁻¹ *
          (size z * Bg.weight 0 (1 / 4) (K' + ℓ) z)) := by unfold size; ring
      _ ≤ (12 * C₁ + 6 * C₂) * ((1 + Real.log K') * (K ^ 2)⁻¹ *
          (size z * Bg.weight 0 (1 / 4) (K' + ℓ) z)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

end PlanarDrift.FlowMeanShort
