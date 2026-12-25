module

public import PlanarDrift.Statements.Bg.Lattice

/-! Proof of `Bg.Comparison.Stmt` (node `b.s7.neumann`; it takes the place of the Fourier variables
of §7.3): a positive kernel which halves two weights. -/

public section

open Filter Topology ENNReal

namespace PlanarDrift

/-- `b.s7.neumann`: comparison. -/
theorem Bg.Comparison.proof : Bg.Comparison.Stmt := by
  intro ι _ N w w₀ k A M hM hw₀ h h0 kw kw₀ x
  have step : ∀ n : ℕ, ∀ x, N x ≤ 2 * A * w x + 2⁻¹ ^ n * M * w₀ x := by
    intro n
    induction n with
    | zero => intro x; simpa using (h0 x).trans le_add_self
    | succ n ih =>
      intro x
      calc N x ≤ A * w x + ∑' y, k x y * (2 * A * w y + 2⁻¹ ^ n * M * w₀ y) :=
            (h x).trans (by gcongr with y; exact ih y)
        _ = A * w x + (2 * A * ∑' y, k x y * w y + 2⁻¹ ^ n * M * ∑' y, k x y * w₀ y) := by
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
            congr 2; ext y; ring
        _ ≤ A * w x + (2 * A * (2⁻¹ * w x) + 2⁻¹ ^ n * M * (2⁻¹ * w₀ x)) := by
            gcongr; exacts [kw x, kw₀ x]
        _ = (A * w x + (2 * 2⁻¹) * (A * w x)) + 2⁻¹ ^ (n + 1) * M * w₀ x := by ring
        _ = 2 * A * w x + 2⁻¹ ^ (n + 1) * M * w₀ x := by
            rw [ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top]; ring
  have lim : Tendsto (fun n : ℕ => 2 * A * w x + 2⁻¹ ^ n * M * w₀ x) atTop
      (𝓝 (2 * A * w x + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h1 : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
    have h2 := ENNReal.Tendsto.mul_const h1 (b := M * w₀ x)
      (Or.inr (ENNReal.mul_ne_top hM (hw₀ x)))
    simpa [mul_assoc] using h2
  simpa using ge_of_tendsto' lim fun n => step n x

end PlanarDrift
