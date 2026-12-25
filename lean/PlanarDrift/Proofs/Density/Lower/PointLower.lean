module

public import PlanarDrift.Statements.Density.Disk
public import PlanarDrift.Proofs.Density.AssemblyBasic

/-! `Density.PointLower.Stmt`, the lower bound in Lemma 10.3, §10.2: the sum over the first
index which succeeds, from `Density.Trials.Stmt`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace DensLower

/-- The expectation of a function of an index with values in `ℕ`. -/
theorem lintegral_comp_nat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {J : Ω → ℕ}
    (hJ : Measurable J) (F : ℕ → ℝ≥0∞) : ∫⁻ ω, F (J ω) ∂μ = ∑' j, F j * μ {ω | J ω = j} := by
  rw [← lintegral_map (f := F) (measurable_of_countable F) hJ, lintegral_countable']
  refine tsum_congr fun j => ?_
  rw [Measure.map_apply hJ (measurableSet_singleton j)]
  rfl

/-- `∑ 32^{-pj} ≤ 2` for `p ≥ 1`. -/
theorem tsum_geometric_le {p : ℝ} (hp : 1 ≤ p) :
    ∑' j : ℕ, ENNReal.ofReal ((32 : ℝ) ^ (-(p * j))) ≤ 2 := by
  have h1 : ∀ j : ℕ, ENNReal.ofReal ((32 : ℝ) ^ (-(p * j))) ≤ (2⁻¹ : ℝ≥0∞) ^ j := fun j => by
    have h2 : (32 : ℝ) ^ (-(p * j)) ≤ (2⁻¹ : ℝ) ^ j := by
      rw [show -(p * j) = -p * (j : ℝ) by ring, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      refine pow_le_pow_left₀ (by positivity) ?_ j
      calc (32 : ℝ) ^ (-p) ≤ 32 ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ 2⁻¹ := by rw [Real.rpow_neg_one]; norm_num
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

end DensLower

/-- Lemma 10.3, the lower bound, §10.2, §10.2. -/
theorem Density.PointLower.proof_of (hT : Density.Trials.Stmt) : Density.PointLower.Stmt := by
  intro μ _ Q hμ p hp
  obtain ⟨B, C, P₀, hB, hC, H⟩ := hT μ Q hμ p hp
  have hp0 : 0 < p := by linarith
  have hQ := hμ.nondegenerate
  refine ⟨B + 15 * p + 1, max P₀ P₀, by positivity, ?_⟩
  refine (H.of_le.and (UnderInduction.of_eventually (P₀ := P₀) hQ
    ((eventually_absorb (2 * C ^ p) (lt_add_one (B + 15 * p))).and
      (eventually_le one_pos)))).mono le_rfl ?_
  rintro Cst P η R - hη hR ⟨h1, h2⟩ r hr x
  obtain ⟨hg0, hg, hg1⟩ := h2 r
  set g := coupling η Q r with hgdef
  obtain ⟨J, hJ, hJ1, hJ2⟩ := h1 (min r R) ⟨le_min hr.1 hR, min_le_right _ _⟩ r
    ⟨min_le_left _ _, by
      rcases le_total r R with h | h
      · rw [min_eq_left h]; linarith [hr.1]
      · rw [min_eq_right h]; exact hr.2⟩ x
  have hρ : ∀ b : Drift, 0 ≤ density η b r x := fun b => ENNReal.toReal_nonneg
  -- the bound for one realization
  have h3 : ∀ b : Drift, density η b r x ^ (-p) ≤
      C ^ p * g ^ (-(15 * p)) * (32 : ℝ) ^ (3 * p * J b) := fun b => by
    rw [Real.rpow_neg (hρ b), ← Real.inv_rpow (hρ b)]
    refine (Real.rpow_le_rpow (inv_nonneg.2 (hρ b)) (hJ1 b) hp0.le).trans (le_of_eq ?_)
    rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hg0.le, ← Real.rpow_natCast 32, ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [show (-5 : ℝ) * (3 * p) = -(15 * p) by ring,
      show (J b : ℝ) * (3 * p) = 3 * p * J b by ring]
    ring
  calc ∫⁻ b : Drift, ENNReal.ofReal (density η b r x ^ (-p)) ∂μ
      ≤ ∫⁻ b : Drift, (fun j : ℕ => ENNReal.ofReal
          (C ^ p * g ^ (-(15 * p)) * (32 : ℝ) ^ (3 * p * j))) (J b) ∂μ :=
        lintegral_mono fun b => ENNReal.ofReal_le_ofReal (h3 b)
    _ = ∑' j : ℕ, ENNReal.ofReal (C ^ p * g ^ (-(15 * p)) * (32 : ℝ) ^ (3 * p * j)) *
          μ {b | J b = j} := DensLower.lintegral_comp_nat hJ fun j : ℕ =>
            ENNReal.ofReal (C ^ p * g ^ (-(15 * p)) * (32 : ℝ) ^ (3 * p * j))
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (C ^ p * g ^ (-(B + 15 * p))) *
          ENNReal.ofReal ((32 : ℝ) ^ (-(p * j))) := by
        refine ENNReal.tsum_le_tsum fun j => (mul_le_mul_right (hJ2 j) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show -(B + 15 * p) = -(15 * p) + -B by ring, Real.rpow_add hg0,
          show -(p * (j : ℝ)) = 3 * p * j + -(4 * p * j) by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 32)]
        ring
    _ ≤ ENNReal.ofReal (C ^ p * g ^ (-(B + 15 * p))) * 2 := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (DensLower.tsum_geometric_le hp) _
    _ = ENNReal.ofReal (2 * C ^ p * g ^ (-(B + 15 * p))) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal hg

end PlanarDrift
