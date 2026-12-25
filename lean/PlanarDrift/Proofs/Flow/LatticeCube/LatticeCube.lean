module

public import PlanarDrift.Statements.Flow.FourStep
public import PlanarDrift.Proofs.Flow.CouplingB.LatticeGreen
public import PlanarDrift.Proofs.Flow.LatticeCube.CubicBounds

/-! Proof of `Flow.LatticeCube.Stmt` (§7.6). The integral over the plane of the difference of
`V = |∇G|² x·∇G / 2` is exact (`integral_cubic_sub`), and the sum over the points with `|x| > 10ℓ`
differs from it by `C ℓ K⁻¹` (`exists_sum_compare`, `exists_cubic_sub_bound`). -/

public section

open MeasureTheory Set
open scoped Gradient

namespace PlanarDrift

namespace LatticeCube

open Kernels CouplingB

theorem cubicSlope_eq (σ K : ℝ) (x : Plane) :
    cubicSlope σ K x = (σ ^ 3)⁻¹ * cubic ((K ^ 2)⁻¹ / σ) x := by
  simp only [cubicSlope, cubic, freeSlope_eq, Fin.sum_univ_two]
  ring

theorem summable_cubicSlope {σ K : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) : Summable ({x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
      fun x => cubicSlope σ K (latticePoint x)) := by
  obtain ⟨C, hC, h⟩ := exists_freeSlope_le
  have hs := ((summable_freeSlope_sq hσ hK hℓ 0).add (summable_freeSlope_sq hσ hK hℓ 1)).mul_left C
  refine hs.of_norm_bounded fun x => ?_
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  by_cases hx : x ∈ {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}
  swap
  · simp only [indicator_of_notMem hx]
    simp
  simp only [indicator_of_mem hx]
  have hx' : 10 * (ℓ : ℝ) < ‖latticePoint x‖ := hx
  have hK0 : 0 < K := by linarith
  have h1 : ∀ i, |latticePoint x i * freeSlope σ K i (latticePoint x)| ≤ C := fun i => by
    have hw : Bg.weight 1 (1 / 4) K x ≤ (1 + ‖latticePoint x‖)⁻¹ := by
      rw [Bg.weight, pow_one, div_eq_mul_inv]
      refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 ?_)
      rw [neg_nonpos]
      positivity
    rw [abs_mul]
    calc _ ≤ (1 + ‖latticePoint x‖) * (C * (1 + ‖latticePoint x‖)⁻¹) := by
          gcongr
          · exact (PiLp.norm_apply_le (latticePoint x) i).trans (by linarith)
          · exact (h σ K i x hσ hK (by linarith)).trans (by gcongr)
      _ = C := by field_simp
  rw [cubicSlope, Fin.sum_univ_two, Fin.sum_univ_two, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos one_half_pos, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have h2 := (abs_add_le _ _).trans (add_le_add (h1 0) (h1 1))
  calc _ ≤ 1 / 2 * (freeSlope σ K 0 (latticePoint x) ^ 2 +
        freeSlope σ K 1 (latticePoint x) ^ 2) * (C + C) := by gcongr
    _ = _ := by ring

end LatticeCube

open LatticeCube in
/-- The lattice sum of §7.6. -/
theorem Flow.LatticeCube.proof : Flow.LatticeCube.Stmt := by
  obtain ⟨M, hM, h⟩ := exists_sum_compare
  obtain ⟨C, hC, h'⟩ := exists_cubic_sub_bound
  obtain ⟨N, hN⟩ := exists_nat_ge (8 * (M * C * 6) + 1)
  have hN1 : (1 : ℝ) ≤ N := le_trans (by linarith [show 0 ≤ 8 * (M * C * 6) by positivity]) hN
  refine ⟨N, fun σ K K' ℓ hσ hK hKK' hK2 hℓ => ⟨summable_cubicSlope hσ hK hℓ, ?_⟩⟩
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hK0 : 0 < K := by linarith
  have hK0' : 0 < K' := by linarith
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  set a := (K' ^ 2)⁻¹ / σ with ha
  set b := (K ^ 2)⁻¹ / σ with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hab : a ≤ b := by rw [ha, hb]; gcongr
  have hF := h' a b ha0 hab
  have h2 := h _ C (b - a) (√a) ℓ hC.le (sub_nonneg.2 hab) (Real.sqrt_pos.2 ha0) hℓ hF
  rw [integral_cubic_sub ha0 hb0 (hF.integrable (Real.sqrt_pos.2 ha0)), sub_neg_eq_add] at h2
  have e1 : ∀ x : Fin 2 → ℤ, {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
        (fun x => cubicSlope σ K' (latticePoint x) - cubicSlope σ K (latticePoint x)) x =
      (σ ^ 3)⁻¹ * {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
        (fun x => cubic a (latticePoint x) - cubic b (latticePoint x)) x := fun x => by
    by_cases hx : x ∈ {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}
    · rw [indicator_of_mem hx, indicator_of_mem hx, cubicSlope_eq, cubicSlope_eq]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  have e2 : Real.log (b / a) = 2 * Real.log (K' / K) := by
    have : b / a = (K' / K) ^ 2 := by rw [ha, hb]; field_simp
    rw [this, Real.log_pow]; norm_num
  have e3 : (b - a) / √a ≤ 6 * K⁻¹ := by
    have j1 : b ≤ 4 * a := by
      rw [ha, hb, ← mul_div_assoc]
      gcongr
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have j2 : √a ≤ 2 * K⁻¹ := by
      rw [Real.sqrt_le_left (by positivity)]
      calc a ≤ b := hab
        _ = (K⁻¹) ^ 2 * σ⁻¹ := by rw [hb, inv_pow]; rfl
        _ ≤ (K⁻¹) ^ 2 * 2 := by
            gcongr
            rw [inv_le_comm₀ hσ0 two_pos]; linarith [hσ.1]
        _ ≤ _ := by nlinarith [sq_nonneg K⁻¹]
    have j3 : 0 < √a := Real.sqrt_pos.2 ha0
    rw [div_le_iff₀ j3]
    have j4 : √a * √a = a := Real.mul_self_sqrt ha0.le
    nlinarith
  simp_rw [e1]
  rw [tsum_mul_left]
  have e4 : (8 * Real.pi ^ 2 * σ ^ 3)⁻¹ * Real.log (K' / K) =
      (σ ^ 3)⁻¹ * ((16 * Real.pi ^ 2)⁻¹ * Real.log (b / a)) := by
    rw [e2]; field_simp; ring
  rw [e4, ← mul_add, abs_mul, abs_of_pos (by positivity)]
  have e5 : (σ ^ 3)⁻¹ ≤ 8 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (8 : ℝ)⁻¹ = (1 / 2) ^ 3 := by norm_num
      _ ≤ _ := by gcongr; exact hσ.1
  calc _ ≤ 8 * (M * C * ℓ * (6 * K⁻¹)) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = 8 * (M * C * 6) * ℓ * K⁻¹ := by ring
    _ ≤ N * (ℓ : ℝ) ^ N * K⁻¹ := by
        gcongr
        · linarith
        · exact le_self_pow₀ hℓ' (by rintro rfl; norm_num at hN1)

end PlanarDrift
