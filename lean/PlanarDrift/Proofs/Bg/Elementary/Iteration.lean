module

public import PlanarDrift.Statements.Bg.Elementary

/-! Proof of `Bg.Iteration.Stmt` (node `b.iteration`, §6.4 of the paper): the iteration over
intervals whose lengths increase. -/

public section

open Set Filter Topology Finset

namespace PlanarDrift

/-- The choice of the ratio of the iteration: `q < 1` with `θ q^(-κ) < 1`. -/
private theorem iteration_ratio {θ κ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hκ : 0 ≤ κ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ θ * q ^ (-κ) < 1 := by
  have hm0 : 0 < (1 + θ) / 2 := by linarith
  have hm1 : (1 + θ) / 2 < 1 := by linarith
  have hκ1 : 0 < κ + 1 := by linarith
  refine ⟨((1 + θ) / 2) ^ (κ + 1)⁻¹, Real.rpow_pos_of_pos hm0 _,
    Real.rpow_lt_one hm0.le hm1 (inv_pos.2 hκ1), ?_⟩
  have hle : (1 + θ) / 2 ≤ (((1 + θ) / 2) ^ (κ + 1)⁻¹) ^ κ := by
    rw [← Real.rpow_mul hm0.le]
    conv_lhs => rw [← Real.rpow_one ((1 + θ) / 2)]
    refine Real.rpow_le_rpow_of_exponent_ge hm0 hm1.le ?_
    rw [inv_mul_le_iff₀ hκ1]
    linarith
  have hpos : 0 < (((1 + θ) / 2) ^ (κ + 1)⁻¹) ^ κ := lt_of_lt_of_le hm0 hle
  rw [Real.rpow_neg (Real.rpow_nonneg hm0.le _), ← div_eq_mul_inv, div_lt_one hpos]
  exact lt_of_lt_of_le (by linarith) hle

theorem Bg.Iteration.proof : Bg.Iteration.Stmt := by
  intro θ κ hθ hθ1 hκ
  obtain ⟨q, hq0, hq1, hr1⟩ := iteration_ratio hθ hθ1 hκ
  set r := θ * q ^ (-κ) with hr
  have hr0 : 0 ≤ r := mul_nonneg hθ (Real.rpow_nonneg hq0.le _)
  have h1q : 0 < 1 - q := by linarith
  have h1r : 0 < 1 - r := by linarith
  refine ⟨(1 - q) ^ (-κ) / (1 - r), div_pos (Real.rpow_pos_of_pos h1q _) h1r, ?_⟩
  intro a b A B Z hab hA hZ h
  have hba : 0 < b - a := by linarith
  set D := A * (1 - q) ^ (-κ) * (b - a) ^ (-κ) with hD
  have hD0 : 0 ≤ D :=
    mul_nonneg (mul_nonneg hA (Real.rpow_nonneg h1q.le _)) (Real.rpow_nonneg hba.le _)
  set t : ℕ → ℝ := fun i => b - q ^ i * (b - a) with ht
  have htmem : ∀ i, t i ∈ Icc a b := by
    intro i
    have h0 : 0 ≤ q ^ i := pow_nonneg hq0.le i
    have h1 : q ^ i ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have h2 : q ^ i * (b - a) ≤ 1 * (b - a) := mul_le_mul_of_nonneg_right h1 hba.le
    have h3 : 0 ≤ q ^ i * (b - a) := mul_nonneg h0 hba.le
    simp only [ht, Set.mem_Icc]
    constructor <;> linarith
  have hstep : ∀ i, Z (t i) ≤ θ * Z (t (i + 1)) + D * (q ^ (-κ)) ^ i := by
    intro i
    have hdiff : t (i + 1) - t i = q ^ i * ((1 - q) * (b - a)) := by
      simp only [ht, pow_succ]
      ring
    have hpos : 0 < t (i + 1) - t i := by
      rw [hdiff]
      exact mul_pos (pow_pos hq0 i) (mul_pos h1q hba)
    have := h (t i) (t (i + 1)) (htmem i).1 (by linarith) (htmem (i + 1)).2
    refine this.trans_eq ?_
    have hqi : (q ^ i) ^ (-κ) = (q ^ (-κ)) ^ i := by
      rw [← Real.rpow_natCast_mul hq0.le, ← Real.rpow_mul_natCast hq0.le, mul_comm]
    rw [hdiff, Real.mul_rpow (pow_nonneg hq0.le i) (mul_nonneg h1q.le hba.le),
      Real.mul_rpow h1q.le hba.le, hqi, hD]
    ring
  have hiter : ∀ n, Z a ≤ θ ^ n * Z (t n) + D * ∑ i ∈ range n, r ^ i := by
    intro n
    induction n with
    | zero => simp [ht]
    | succ n ih =>
      have h1 := mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg hθ n)
      have h2 : θ ^ n * (θ * Z (t (n + 1)) + D * (q ^ (-κ)) ^ n)
          = θ ^ (n + 1) * Z (t (n + 1)) + D * r ^ n := by
        rw [hr, mul_pow]
        ring
      rw [sum_range_succ, mul_add]
      linarith
  have hbound : ∀ n, Z a ≤ θ ^ n * B + D * (1 - r)⁻¹ := by
    intro n
    refine (hiter n).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (hZ _ (htmem n)).2 (pow_nonneg hθ n)
    · refine mul_le_mul_of_nonneg_left ?_ hD0
      rw [← tsum_geometric_of_lt_one hr0 hr1]
      exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun i _ => pow_nonneg hr0 i
  have hlim : Tendsto (fun n => θ ^ n * B + D * (1 - r)⁻¹) atTop (𝓝 (0 * B + D * (1 - r)⁻¹)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ1).mul_const B).add_const _
  have := ge_of_tendsto' hlim hbound
  refine this.trans_eq ?_
  rw [hD]
  ring

end PlanarDrift
