module

public import PlanarDrift.Proofs.Residual.CovTail.Main
public import PlanarDrift.Statements.Sharp.Iterated

/-! Target `Sharp.CovTail`, Step 3 of the proof of Lemma 11.8, §11.4, with the bound `g²`
of the paper. The proof is that of `Residual.CovTail` (`Proofs/Residual/CovTail`); only the last
step of the sum of the exponential bounds is sharper: with `u = g⁻¹ ≥ K ≥ 100` one has
`K exp(2u - u³/K) ≤ K exp(-3u) ≤ K g³ ≤ g²`. -/

public section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace SharpCovTail

open LeadingB

/-- `K exp(2g⁻¹ - K⁻¹ g⁻³) ≤ g²` if `K g ≤ 1` and `K ≥ 100`, §11.4. -/
lemma exp_le_sq {g K : ℝ} (hg : 0 < g) (hK : 100 ≤ K) (hKg : K * g ≤ 1) :
    K * Real.exp (2 * g⁻¹ - K⁻¹ * g⁻¹ ^ 3) ≤ g ^ 2 := by
  have hK0 : 0 < K := by linarith
  set u := g⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hg
  have h1 : K ≤ u := by
    rw [hu, le_inv_comm₀ hK0 hg, ← one_div, le_div_iff₀ hK0]
    linarith
  have h2 : u ^ 2 ≤ K⁻¹ * u ^ 3 := by
    rw [inv_mul_eq_div, le_div_iff₀ hK0, pow_succ u 2]
    gcongr
  have h3 : 2 * u - K⁻¹ * u ^ 3 ≤ -(3 * u) := by
    have : 100 * u ≤ u ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hK.trans h1) hu0.le
    linarith
  have h4 : u ^ 3 ≤ Real.exp (3 * u) := by
    rw [show (3 : ℝ) * u = (3 : ℕ) * u by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hu0.le (by linarith [Real.add_one_le_exp u]) 3
  have h5 : Real.exp (-(3 * u)) ≤ g ^ 3 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), ← inv_pow]
    exact h4
  calc _ ≤ K * g ^ 3 := by
        gcongr
        exact (Real.exp_le_exp.2 h3).trans h5
    _ = (K * g) * g ^ 2 := by ring
    _ ≤ 1 * g ^ 2 := by gcongr
    _ = _ := one_mul _

/-- The sum of the exponential bounds over `|z| > g⁻³` is at most `g²`. -/
lemma tail_sum_sq {S : Scales} {B β K : ℝ} (hB : 0 ≤ B) (hβ : 0 < β) (hK : 100 ≤ K)
    (hKβ : β⁻¹ ≤ K)
    (hKB : B * ∑' z : Fin 2 → ℤ, Real.exp (-(β * ‖latticePoint z‖)) ≤ K) (hQ : 0 < S.Q)
    (N : Numbers S K) {q : (Fin 2 → ℤ) → ℝ}
    (hq : ∀ z, 6 ≤ ‖latticePoint z‖ →
      |q z| ≤ B * S.r₀ ^ 2 * Real.exp (-(2 * β * ‖latticePoint z‖))) :
    ∑' z, {z | S.g ^ (-3 : ℝ) < ‖latticePoint z‖}.indicator (fun z => |q z|) z ≤ S.g ^ 2 := by
  have hg := N.g_pos
  have hK0 : 0 < K := by linarith
  have hu : K ≤ S.g⁻¹ := by
    rw [le_inv_comm₀ hK0 hg, ← one_div, le_div_iff₀ hK0]
    linarith [N.small]
  have e3 : S.g ^ (-3 : ℝ) = S.g⁻¹ ^ 3 := by
    rw [Real.rpow_neg hg.le, inv_pow]; norm_cast
  have hu3 : S.g⁻¹ ≤ S.g⁻¹ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  set D := B * Real.exp (2 * S.g⁻¹ - K⁻¹ * S.g⁻¹ ^ 3) with hD
  have hle (z : Fin 2 → ℤ) : {z | S.g ^ (-3 : ℝ) < ‖latticePoint z‖}.indicator
      (fun z => |q z|) z ≤ D * Real.exp (-(β * ‖latticePoint z‖)) := by
    by_cases hz : S.g ^ (-3 : ℝ) < ‖latticePoint z‖
    · rw [indicator_of_mem (by exact hz)]
      rw [e3] at hz
      refine (hq z (by linarith)).trans ?_
      have h1 : S.r₀ ^ 2 ≤ Real.exp (2 * S.g⁻¹) := by
        have := pow_le_pow_left₀ (by linarith [N.one_le_r₀]) (N.r₀_le_exp hQ) 2
        rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at this
      have h2 : K⁻¹ ≤ β := inv_le_of_inv_le₀ hβ hKβ
      have h3 : K⁻¹ * S.g⁻¹ ^ 3 ≤ β * ‖latticePoint z‖ := by gcongr
      calc _ ≤ B * Real.exp (2 * S.g⁻¹) * Real.exp (-(2 * β * ‖latticePoint z‖)) := by gcongr
        _ ≤ B * Real.exp (2 * S.g⁻¹) *
            Real.exp (-(K⁻¹ * S.g⁻¹ ^ 3) + -(β * ‖latticePoint z‖)) := by
            gcongr
            linarith
        _ = _ := by rw [hD, sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
    · rw [indicator_of_notMem (by exact hz)]
      positivity
  have hs := (LatticeBg.summable_exp hβ).mul_left D
  have h0 (z : Fin 2 → ℤ) : 0 ≤ {z | S.g ^ (-3 : ℝ) < ‖latticePoint z‖}.indicator
      (fun z => |q z|) z := indicator_nonneg (fun _ _ => abs_nonneg _) z
  have hs' := Summable.of_nonneg_of_le h0 hle hs
  refine (hs'.tsum_le_tsum hle hs).trans ?_
  rw [tsum_mul_left]
  calc _ = (B * ∑' z : Fin 2 → ℤ, Real.exp (-(β * ‖latticePoint z‖))) *
        Real.exp (2 * S.g⁻¹ - K⁻¹ * S.g⁻¹ ^ 3) := by rw [hD]; ring
    _ ≤ K * Real.exp (2 * S.g⁻¹ - K⁻¹ * S.g⁻¹ ^ 3) := by gcongr
    _ ≤ S.g ^ 2 := exp_le_sq hg hK N.small

end SharpCovTail

open CovTail LeadingB SharpCovTail in
/-- Step 3 of Lemma 11.8 with the bound `g²`, §11.4. -/
theorem Sharp.CovTail.proof_of (hpar : Residual.Params.Stmt) (hF : Flow.Displacement.Stmt) :
    Sharp.CovTail.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨K₀, -, hKb⟩ := exists_profile_bound hω
  obtain ⟨C, c, hC, hc, hD⟩ := standing_displaced hF hμ
  set κ := min (c / 4) (1 / 8) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκc : 4 * κ ≤ c := by linarith [min_le_left (c / 4) (1 / 8)]
  have hκ8 : 8 * κ ≤ 1 := by linarith [min_le_right (c / 4) (1 / 8)]
  set B := 3 * (√(8 * (C + 1)) * expInt (κ / 2) * (3 * (28 * K₀) * expMass)) ^ 2 with hB
  set L := ∑' z : Fin 2 → ℤ, Real.exp (-(κ / 24 * ‖latticePoint z‖)) with hL
  set K := max 100 (max (κ / 24)⁻¹ (B * L)) with hK
  have hK1 : 100 ≤ K := le_max_left _ _
  refine ⟨100, fun A hA => ?_⟩
  refine standing_mono hμ (standing_and (standing_numbers Residual.SmallPower.proof hpar hμ
    (by linarith : 1 ≤ K) hA) (hD A)) ?_
  rintro S - - hSl ⟨N, hDS⟩ p hp
  refine tail_sum_sq (B := B) (β := κ / 24) (by positivity) (by positivity) hK1
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    hSl.nondegenerate N fun z hz => ?_
  have h := abs_cov_cell_le (Model.Measurable.proof_of Resolvent.Born.proof) Killed.Solves.proof
    (Killed.Order.proof_of Killed.Solves.proof Resolvent.Law.proof Resolvent.Solves.proof
      Resolvent.Unique.proof) (Killed.Local.proof_of Killed.Solves.proof Killed.Adjoint.proof)
    hSl (hDS N.one_le_r₀ N.ind) hC
    ⟨N.eta_mem.1.le, N.eta_mem.2⟩ N.one_le_r₀ N.sigma hκ0 hκc hκ8 hω hKb hp hz
  rwa [show κ / 12 = 2 * (κ / 24) by ring] at h

end PlanarDrift
