module

public import PlanarDrift.Statements.Flow.Coupling
public import PlanarDrift.Proofs.Bg.Lattice.Sum
public import PlanarDrift.Proofs.Flow.CouplingB.SlopeBounds
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! Proof of `Flow.LatticeGreen.Stmt` ((2.7), `u.s7.riemann`, §7.6). The integral of
the difference of `(∂_i G)²` over the plane is exact (`integral_slope_sub`), and the sum over the
points with `|x| > 10ℓ` differs from it by `C ℓ K⁻¹` (`exists_sum_slopeDiff`). -/

public section

open MeasureTheory Set
open scoped Gradient

namespace PlanarDrift

namespace CouplingB

open Kernels

theorem freeSlope_eq (σ K : ℝ) (i : Fin 2) (x : Plane) :
    freeSlope σ K i x = σ⁻¹ * (∇ (yukawa ((K ^ 2)⁻¹ / σ)) x) i := by
  have h : fderiv ℝ (fun y => σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) y) x =
      σ⁻¹ • fderiv ℝ (yukawa ((K ^ 2)⁻¹ / σ)) x :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := yukawa ((K ^ 2)⁻¹ / σ)) σ⁻¹) x
  rw [freeSlope, gradient, h, map_smul]
  rfl

/-- `√(θ/σ) ≥ (2K)⁻¹`. -/
theorem half_le_sqrt {σ K : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K) :
    1 / 2 / K ≤ √((K ^ 2)⁻¹ / σ) := by
  have hσ0 : 0 < σ := by linarith [hσ.1]
  refine Real.le_sqrt_of_sq_le ?_
  have h : 1 / 4 ≤ σ⁻¹ := by rw [le_inv_comm₀ (by positivity) hσ0]; linarith [hσ.2]
  calc (1 / 2 / K) ^ 2 = (K ^ 2)⁻¹ * (1 / 4) := by field_simp; norm_num
    _ ≤ (K ^ 2)⁻¹ * σ⁻¹ := by gcongr
    _ = _ := (div_eq_mul_inv _ _).symm

/-- The size of the slope: `|∂_i G(x)| ≤ C (1+|x|)⁻¹ e^{-|x|/(4K)}` for `|x| ≥ 1`. -/
theorem exists_freeSlope_le : ∃ C : ℝ, 0 < C ∧ ∀ (σ K : ℝ) (i : Fin 2) (x : Fin 2 → ℤ),
    σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → 1 ≤ ‖latticePoint x‖ →
    |freeSlope σ K i (latticePoint x)| ≤ C * Bg.weight 1 (1 / 4) K x := by
  obtain ⟨C, hC, h⟩ := exists_iteratedFDeriv_yukawa_le le_rfl
  refine ⟨4 * C, by positivity, fun σ K i x hσ hK hx => ?_⟩
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hK0 : 0 < K := by linarith
  have hx0 : 0 < ‖latticePoint x‖ := by linarith
  have h1 := h ((K ^ 2)⁻¹ / σ) (latticePoint x) (by positivity) (norm_pos_iff.1 hx0)
  rw [pow_one, ← Basic.norm_gradient_eq_iteratedFDeriv] at h1
  have h2 := half_le_sqrt hσ hK
  rw [freeSlope_eq, abs_mul, abs_of_pos (inv_pos.2 hσ0)]
  have h3 : σ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hσ0 two_pos]; linarith [hσ.1]
  have h4 : ‖latticePoint x‖⁻¹ ≤ 2 * (1 + ‖latticePoint x‖)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ hx0]; linarith
  have h5 : Real.exp (-(√((K ^ 2)⁻¹ / σ) * ‖latticePoint x‖ / 2)) ≤
      Real.exp (-(1 / 4 * ‖latticePoint x‖ / K)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have := mul_le_mul_of_nonneg_right h2 hx0.le
    calc _ = 1 / 2 / K * ‖latticePoint x‖ / 2 := by ring
      _ ≤ _ := by linarith
  calc _ ≤ 2 * (C * (2 * (1 + ‖latticePoint x‖)⁻¹) *
        Real.exp (-(1 / 4 * ‖latticePoint x‖ / K))) := by
        refine mul_le_mul h3 (((PiLp.norm_apply_le _ i).trans h1).trans ?_) (abs_nonneg _)
          zero_le_two
        rw [div_eq_mul_inv]
        gcongr
    _ = _ := by rw [Bg.weight, pow_one]; ring

theorem summable_freeSlope_sq {σ K : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (i : Fin 2) : Summable ({x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
      fun x => freeSlope σ K i (latticePoint x) ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_freeSlope_le
  obtain ⟨C', h'⟩ := Bg.LatticeSum.proof (1 / 2) (by norm_num)
  refine ((h' K 2 hK).1.mul_left (C ^ 2)).of_nonneg_of_le
    (fun x => indicator_nonneg (fun _ _ => sq_nonneg _) x) fun x => ?_
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hC2 : 0 ≤ C ^ 2 * Bg.weight 2 (1 / 2) K x := by unfold Bg.weight; positivity
  by_cases hx : x ∈ {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}
  swap
  · rwa [indicator_of_notMem hx]
  rw [indicator_of_mem hx]
  · have hx' : 10 * (ℓ : ℝ) < ‖latticePoint x‖ := hx
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (h σ K i x hσ hK (by linarith)) 2
    rw [sq_abs, mul_pow] at h1
    have e : Bg.weight 1 (1 / 4) K x ^ 2 = Bg.weight 2 (1 / 2) K x := by
      rw [Bg.weight, Bg.weight, div_pow, ← Real.exp_nat_mul, pow_one]
      congr 2
      push_cast
      ring
    rwa [e] at h1

end CouplingB

open CouplingB in
/-- (2.7) and `u.s7.riemann`, §7.6. -/
theorem Flow.LatticeGreen.proof : Flow.LatticeGreen.Stmt := by
  obtain ⟨C, hC, h⟩ := exists_sum_slopeDiff
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * (C * 6) + 1)
  have hN1 : (1 : ℝ) ≤ N := le_trans (by linarith [show 0 ≤ 4 * (C * 6) by positivity]) hN
  refine ⟨N, fun σ K K' ℓ i hσ hK hKK' hK2 hℓ => ⟨summable_freeSlope_sq hσ hK hℓ i, ?_⟩⟩
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hK0 : 0 < K := by linarith
  have hK0' : 0 < K' := by linarith
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  set a := (K' ^ 2)⁻¹ / σ with ha
  set b := (K ^ 2)⁻¹ / σ with hb
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by rw [ha, hb]; gcongr
  obtain ⟨h1, h2⟩ := h i a b ℓ ha0 hab hℓ
  have e1 : ∀ x : Fin 2 → ℤ, {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
        (fun x => freeSlope σ K' i (latticePoint x) ^ 2 -
          freeSlope σ K i (latticePoint x) ^ 2) x = (σ ^ 2)⁻¹ *
      {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
        (fun x => slopeDiff i a b (latticePoint x)) x := fun x => by
    by_cases hx : x ∈ {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}
    · rw [indicator_of_mem hx, indicator_of_mem hx, freeSlope_eq, freeSlope_eq, slopeDiff]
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
  have e4 : (4 * Real.pi * σ ^ 2)⁻¹ * Real.log (K' / K) =
      (σ ^ 2)⁻¹ * ((8 * Real.pi)⁻¹ * Real.log (b / a)) := by
    rw [e2]; field_simp; ring
  rw [e4, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  have e5 : (σ ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith [hσ.1]
  calc _ ≤ 4 * (C * ℓ * (6 * K⁻¹)) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = 4 * (C * 6) * ℓ * K⁻¹ := by ring
    _ ≤ N * (ℓ : ℝ) ^ N * K⁻¹ := by
        gcongr
        · linarith
        · exact le_self_pow₀ hℓ' (by rintro rfl; norm_num at hN1)

end PlanarDrift
