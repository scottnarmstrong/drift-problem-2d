module

public import PlanarDrift.Statements.Flow.Six
public import PlanarDrift.Proofs.Flow.BlocksMixed.Sums
public import PlanarDrift.Proofs.Flow.Bonds.MeanBond
public import PlanarDrift.Proofs.Flow.Bonds.MeanSum
public import PlanarDrift.Proofs.Flow.Clusters.Isolated
public import PlanarDrift.Proofs.Flow.Diffusivity.Bounds
public import PlanarDrift.Proofs.Flow.FreeSum.FreeSum
public import PlanarDrift.Proofs.Flow.MeanDot.Main

/-! `Flow.BlocksMixed.Stmt`, §7.6: the divisions of five or six corrections with a block which is
not consecutive contribute at most `Λ ε⁵` and `Λ ε⁶ K²`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

open FlowDiff FlowMixed in
/-- §7.6: divisions with a block which is not consecutive. -/
theorem Flow.BlocksMixed.proof : Flow.BlocksMixed.Stmt := by
  intro L
  obtain ⟨C₁, g₁, hg₁, H1⟩ := exists_levels Flow.MeanBond.proof Flow.MeanDot.proof
    (Flow.MeanSum.proof_of Flow.FreeSum.proof) L
  obtain ⟨E, hE, HE⟩ := exists_weightSums
  obtain ⟨a, ha, Ha⟩ := exists_nearSum
  have b1 := LogBd.logs C₁
  have b2 := LogBd.logs L
  have num {x : ℝ} (hx : 0 ≤ x) := LogBd.const hx
  have c2 : LogBd fun g => 2 * logs L g := (num zero_le_two).mul b2
  have hv : LogBd fun g => 1 + Real.log g⁻¹ :=
    (LogBd.logs 1).of_le fun g hg => ⟨by linarith [one_le_logvar hg], by simp [logs]⟩
  have hlg := ((num zero_le_two).mul ((num (by norm_num : (0 : ℝ) ≤ 3)).add b2)).mul hv
  have hN := (num (Nat.cast_nonneg a)).mul (c2.pow a)
  have hP (m : ℕ) := ((num (by norm_num : (0 : ℝ) ≤ 9)).mul (b1.pow 2)).mul
    ((c2.pow (m + 1)).mul (b1.pow m))
  have hS (m : ℕ) := ((num (by norm_num : (0 : ℝ) ≤ 5)).mul b2).mul
    (((num (by norm_num : (0 : ℝ) ≤ 27)).mul b2).pow m)
  obtain ⟨C₅, h5⟩ := (hP 4).mul ((hS 4).mul ((hN.pow 4).mul ((num hE).mul hlg)))
  obtain ⟨C₆, h6⟩ := (hP 5).mul ((num (by norm_num : (0 : ℝ) ≤ 9)).mul
    (((hS 5).mul (num zero_le_two)).mul ((hN.pow 5).mul (((num hE).pow 2).mul
      ((c2.pow 2).mul ((num zero_le_one).add hlg))))))
  refine ⟨C₅ + C₆, g₁, hg₁, fun g σ K A ℓ R D μ _ Q hg hr hR hμ hD => ?_⟩
  have hgm := hr.g_mem
  have hℓ : 1 ≤ ℓ := by have := hr.three_le; omega
  have hK := hr.length_mem.1
  have hc := Cor.of Flow.MeanCorrection.proof (Flow.Isolated.proof_of Flow.MeanCorrection.proof)
    hμ hℓ hD
  have hT : IsMeanCorrection ℓ A (∫ d, D d ∂μ) :=
    (Flow.MeanCorrection.proof μ Q hμ ℓ A D hℓ hD).1.2
  have hl : Level (logs C₁ g) K ℓ (lawBond μ K R D) (∫ d, D d ∂μ) :=
    (H1 g σ K K A ℓ R R _ hg ⟨hr, hr, le_rfl, by linarith, hR, hR⟩ hT).fst
  have hℓ' := hl.one_le_side
  have p1 : 0 ≤ logs C₁ g := logs_nonneg hgm.1 hgm.2.le
  have p2 : 0 ≤ logs L g := logs_nonneg hgm.1 hgm.2.le
  have hA := hc.two_nonneg
  have hA1 := hr.size_le
  have hℓl := hr.side_le
  have hε := (eps_mem hgm).1
  have hv1 := one_le_logvar hgm
  have hM : 1 ≤ K + ℓ := by linarith
  have hlog : Real.log (2 * (K + ℓ)) ≤ 2 * (3 + logs L g) * (1 + Real.log g⁻¹) := by
    refine log_two_mul_le hgm hM (by linarith) ?_
    have e1 : 1 ≤ g⁻¹ := (one_le_inv₀ hgm.1).2 hgm.2.le
    have e2 : g ^ (-(1 / 3) : ℝ) ≤ g⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hgm.1 hgm.2.le (by norm_num)
    have e3 := hr.length_mem.2
    have e4 := hr.side_le.trans (le_mul_of_one_le_right p2 e1)
    linarith
  have hlog0 : 0 ≤ Real.log (2 * (K + ℓ)) := Real.log_nonneg (by linarith)
  have hN1 : (1 : ℝ) ≤ a * (2 * ℓ : ℝ) ^ a :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast ha) (one_le_pow₀ (by linarith))
  have h5' := (h5 g hgm).2.trans (logs_mono (Nat.le_add_right C₅ C₆) hgm)
  have h6' := (h6 g hgm).2.trans (logs_mono (Nat.le_add_left C₆ C₅) hgm)
  set ε := g ^ (49 / 100 : ℝ)
  set l := logs L g
  set G := logs C₁ g
  set v := 1 + Real.log g⁻¹
  have hA2 : 2 * A ≤ 2 * l * ε := by linarith
  have hMK : K + ℓ ≤ 2 * l * K := by nlinarith
  refine ⟨fun c hc5 hn => ?_, fun c hc6 hn => ?_⟩
  · refine (abs_blocks_sum_le hc hμ hℓ hD hl c (fun k => (five_card c hc5 k).2) (by positivity)
      (tsum_five_le hN1 hℓ hK rfl (HE _ hM) (Ha ℓ hℓ) hc5 hn)).trans ?_
    calc _ ≤ 9 * G ^ 2 * ((2 * l * ε) ^ (4 + 1) * G ^ 4) * (5 * l * (27 * l) ^ 4 *
          ((a * (2 * l) ^ a) ^ 4 * (E * (2 * (3 + l) * v)))) := by gcongr
      _ = 9 * G ^ 2 * ((2 * l) ^ (4 + 1) * G ^ 4) * (5 * l * (27 * l) ^ 4 *
          ((a * (2 * l) ^ a) ^ 4 * (E * (2 * (3 + l) * v)))) * ε ^ 5 := by
          rw [mul_pow (2 * l) ε]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5' (by positivity)
  · refine (abs_blocks_sum_le hc hμ hℓ hD hl c (fun k => (six_card c hc6 k).2) (by positivity)
      (tsum_six_le hE hN1 hℓ hK rfl (HE _ hM) (Ha ℓ hℓ) hc6 hn)).trans ?_
    calc _ ≤ 9 * G ^ 2 * ((2 * l * ε) ^ (5 + 1) * G ^ 5) * (9 * (5 * l * (27 * l) ^ 5 * 2 *
          ((a * (2 * l) ^ a) ^ 5 * (E ^ 2 * ((2 * l * K) ^ 2 *
            (1 + 2 * (3 + l) * v)))))) := by gcongr
      _ = 9 * G ^ 2 * ((2 * l) ^ (5 + 1) * G ^ 5) * (9 * (5 * l * (27 * l) ^ 5 * 2 *
          ((a * (2 * l) ^ a) ^ 5 * (E ^ 2 * ((2 * l) ^ 2 *
            (1 + 2 * (3 + l) * v)))))) * (ε ^ 6 * K ^ 2) := by
          rw [mul_pow (2 * l) ε, mul_pow (2 * l) K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h6' (by positivity)
      _ = _ := by ring

end PlanarDrift
