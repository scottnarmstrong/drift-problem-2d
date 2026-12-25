module

public import PlanarDrift.Proofs.Bg.FracNorms.Duality

/-! The norm of order `s` from a rate `3^{-ti}`, `t > s`, for the distances from the averages over
the cells of generation `i`. For `Bg.FracMul` (§12.3) and `Bg.InteriorHalf` (§8.2). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.FracNorms

lemma exists_posNorm_le_of_rate {s t : ℝ} (hst : s < t) : ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : Plane) (l : ℝ)
      (Ψ : Plane → E) (B : ℝ≥0∞), avgNorm 2 z l Ψ ≤ B →
      (∀ i : ℕ, avgNorm 2 z l (fun x => Ψ x - cellMean z l i Ψ x) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-(t * i))) * B) →
      posNorm s z l Ψ ≤ ENNReal.ofReal C * B := by
  set r := (3 : ℝ) ^ (-(2 * (t - s))) with hr
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0 < r := by positivity
  have hS : 0 ≤ ∑' i : ℕ, r ^ i := tsum_nonneg fun _ => by positivity
  refine ⟨√(1 + ∑' i : ℕ, r ^ i), by positivity, fun E _ _ z l Ψ B h0 h => rpow_half_le ?_⟩
  rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity),
    ENNReal.ofReal_add zero_le_one hS, add_mul, ENNReal.ofReal_one, one_mul]
  refine add_le_add (by gcongr) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_of_lt_one hr0.le
    hr1), ← ENNReal.tsum_mul_right, fracSq]
  refine ENNReal.tsum_le_tsum fun i => ?_
  calc _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) *
        (ENNReal.ofReal ((3 : ℝ) ^ (-(t * i))) * B) ^ 2 := by gcongr; exact h i
    _ = _ := by
        rw [mul_pow, ← mul_assoc, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul_natCast (by norm_num),
          ← Real.rpow_add (by norm_num), hr, ← Real.rpow_mul_natCast (by norm_num)]
        congr 4
        push_cast
        ring

end PlanarDrift.FracNorms
