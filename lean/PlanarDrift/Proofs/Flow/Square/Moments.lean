module

public import PlanarDrift.Statements.Flow.Escape
public import PlanarDrift.Proofs.Model.KilledB.Basic
public import PlanarDrift.Proofs.Model.KilledB.Order
public import PlanarDrift.Proofs.Model.Resolvent.Kernel
public import PlanarDrift.Proofs.Model.SetupSpace
public import Mathlib.Analysis.PSeries

/-! `Flow.Moments.Stmt` (7.27), §7.7: the distances are divided into the intervals
`[iK², (i+1)K²)`. The probability of the `i`-th one is bounded by `Flow.Escape` with `d = iK²`, and
the bound does not depend on `K`. In place of Minkowski's inequality we use that a sum is at most
`∑ (i+1)⁻²` times the supremum of the terms multiplied by `(i+1)²`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowSquare

variable {a K : ℝ} {b : Plane → Plane}

/-- The resolvent of the complement of a disk, §7.7. -/
theorem resolventLaw_compl_ball_le (hK : Killed.Solves.Stmt) (hO : Killed.Order.Stmt) (hK0 : 0 < K)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (y : Plane) (d : ℝ) :
    resolventLaw a b K y (Metric.ball y d)ᶜ ≤
      ENNReal.ofReal (exitProb (Metric.ball y d) a b K y) := by
  have hB : IsOpen (Metric.ball y d) := Metric.isOpen_ball
  have hprob := KilledB.isProbabilityMeasure_resolventLaw Resolvent.Law.proof (η := a) hK0 hb hb1 y
  have h := hO (Metric.ball y d) univ a K b hB isOpen_univ (subset_univ _) hK0 hb hb1
  have hle : killedLaw (Metric.ball y d) a b K y ≤ resolventLaw a b K y := by
    rw [← h.1 y]; exact (h.2.1 y).1
  have h0 : killedLaw (Metric.ball y d) a b K y (Metric.ball y d)ᶜ = 0 := by
    rw [killedLaw, Measure.smul_apply, KilledB.killedGreen_compl hK hB (.inl (by positivity)) hb
      hb1, smul_zero]
  have h1 : killedLaw (Metric.ball y d) a b K y univ ≤ resolventLaw a b K y (Metric.ball y d) := by
    rw [← measure_add_measure_compl hB.measurableSet, h0, add_zero]
    exact hle _
  have h2 : resolventLaw a b K y (Metric.ball y d) ≠ ∞ := measure_ne_top _ _
  rw [prob_compl_eq_one_sub hB.measurableSet, exitProb, measureReal_def,
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top h2 h1)]
  exact tsub_le_tsub_left h1 1

/-- The distances in the intervals `[iL, (i+1)L)`. -/
theorem lintegral_pow_le {π : Measure Plane} {L : ℝ} (hL : 0 < L) (y : Plane) (n : ℕ) :
    ∫⁻ y', ‖y' - y‖ₑ ^ n ∂π ≤ ∑' i : ℕ, ENNReal.ofReal (((i : ℝ) + 1) * L) ^ n *
      π (Metric.ball y (i * L))ᶜ := by
  have hm : ∀ i : ℕ, MeasurableSet (Metric.ball y (i * L))ᶜ := fun i =>
    Metric.isOpen_ball.measurableSet.compl
  calc _ ≤ ∫⁻ y', ∑' i : ℕ, (Metric.ball y (i * L))ᶜ.indicator
        (fun _ => ENNReal.ofReal (((i : ℝ) + 1) * L) ^ n) y' ∂π := by
        refine lintegral_mono fun y' => ?_
        set i := ⌊‖y' - y‖ / L⌋₊
        have h1 : (i : ℝ) * L ≤ ‖y' - y‖ := by
          rw [← le_div_iff₀ hL]; exact Nat.floor_le (by positivity)
        have h2 : ‖y' - y‖ ≤ (i + 1) * L := by
          rw [← div_le_iff₀ hL]; exact (Nat.lt_floor_add_one _).le
        refine le_trans ?_ (ENNReal.le_tsum i)
        rw [indicator_of_mem (by
          rw [mem_compl_iff, Metric.mem_ball, dist_eq_norm]; exact not_lt.2 h1), ← ofReal_norm]
        gcongr
    _ = _ := by
        rw [lintegral_tsum fun i => (measurable_const.indicator (hm i)).aemeasurable]
        exact tsum_congr fun i => by rw [lintegral_indicator_const (hm i)]

/-- The sum of the inverse squares. -/
theorem tsum_inv_sq_ne_top : ∑' i : ℕ, (((i : ℝ≥0∞) + 1) ^ 2)⁻¹ ≠ ∞ := by
  have h : Summable fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2))
    simpa using this
  have e : ∀ i : ℕ, (((i : ℝ≥0∞) + 1) ^ 2)⁻¹ = ENNReal.ofReal (((i : ℝ) + 1) ^ 2)⁻¹ := fun i => by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  simp only [e]
  exact h.tsum_ofReal_ne_top

/-- A power of a sum is at most a sum of powers with polynomial weights. -/
theorem tsum_pow_le (H : ℕ → ℝ≥0∞) (h1 : ∀ i, H i ≤ 1) (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (∑' i : ℕ, ((i : ℝ≥0∞) + 1) ^ n * H i) ^ m ≤
      (∑' i : ℕ, (((i : ℝ≥0∞) + 1) ^ 2)⁻¹) ^ m *
        ∑' i : ℕ, ((i : ℝ≥0∞) + 1) ^ ((n + 2) * m) * H i := by
  set T := ⨆ i : ℕ, ((i : ℝ≥0∞) + 1) ^ (n + 2) * H i with hT
  have h2 : ∑' i : ℕ, ((i : ℝ≥0∞) + 1) ^ n * H i ≤ (∑' i : ℕ, (((i : ℝ≥0∞) + 1) ^ 2)⁻¹) * T := by
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun i => ?_
    have h0 : ((i : ℝ≥0∞) + 1) ^ 2 ≠ 0 := pow_ne_zero _ (by simp)
    have h0' : ((i : ℝ≥0∞) + 1) ^ 2 ≠ ∞ := by finiteness
    calc _ = (((i : ℝ≥0∞) + 1) ^ 2)⁻¹ * (((i : ℝ≥0∞) + 1) ^ (n + 2) * H i) := by
          rw [pow_add, mul_comm (((i : ℝ≥0∞) + 1) ^ n) (((i : ℝ≥0∞) + 1) ^ 2), mul_assoc,
            ← mul_assoc (((i : ℝ≥0∞) + 1) ^ 2)⁻¹, ENNReal.inv_mul_cancel h0 h0', one_mul]
      _ ≤ _ := by gcongr; exact le_iSup (fun i : ℕ => ((i : ℝ≥0∞) + 1) ^ (n + 2) * H i) i
  refine (pow_le_pow_left' h2 m).trans ?_
  rw [mul_pow]
  gcongr
  rw [hT, ENNReal.iSup_pow]
  refine iSup_le fun i => le_trans ?_ (ENNReal.le_tsum i)
  rw [mul_pow, ← pow_mul]
  gcongr
  calc H i ^ m ≤ H i ^ 1 := pow_le_pow_right_of_le_one' (h1 i) (Nat.one_le_iff_ne_zero.2 hm)
    _ = H i := pow_one _

/-- The exponential beats the polynomial weights. -/
theorem tsum_weight_ne_top {c C : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑' i : ℕ, ((i : ℝ≥0∞) + 1) ^ N * ENNReal.ofReal (C * Real.exp (-(c * i))) ≠ ∞ := by
  have h : Summable fun i : ℕ =>
      |C| * Real.exp c * (((i : ℝ) + 1) ^ N * Real.exp (-c * (i + 1))) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul N hc)
    simpa using this
  refine ne_top_of_le_ne_top h.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun i => ?_)
  have e : ((i : ℝ≥0∞) + 1) ^ N = ENNReal.ofReal (((i : ℝ) + 1) ^ N) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [e, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : Real.exp c * Real.exp (-c * (i + 1)) = Real.exp (-(c * i)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ ((i : ℝ) + 1) ^ N * (|C| * Real.exp (-(c * i))) := by gcongr; exact le_abs_self C
    _ = _ := by rw [← e2]; ring

end PlanarDrift.FlowSquare

open PlanarDrift.FlowSquare

namespace PlanarDrift

/-- (7.27), §7.7. -/
theorem Flow.Moments.proof_of (hE : Flow.Escape.Stmt) (hS : Killed.Solves.Stmt)
    (hO : Killed.Order.Stmt) : Flow.Moments.Stmt := by
  obtain ⟨δ₀, C, c, hδ₀, hc, hE⟩ := hE
  refine ⟨δ₀, hδ₀, fun n m => ?_⟩
  set W := (∑' i : ℕ, (((i : ℝ≥0∞) + 1) ^ 2)⁻¹) ^ m * ∑' i : ℕ, ((i : ℝ≥0∞) + 1) ^ ((n + 2) * m) *
    ENNReal.ofReal (max C 1 * Real.exp (-(c * i))) with hW
  have hWt : W ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top tsum_inv_sq_ne_top)
    (tsum_weight_ne_top hc _)
  refine ⟨max W.toReal 1, fun μ _ a σ ha hσ hμ hanch K x hK => ?_⟩
  have hK0 : 0 < K := by linarith
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  -- the majorants for the distances `i K²`
  have hex : ∀ i : ℕ, ∃ H : Drift → ℝ≥0∞, Measurable H ∧ (∀ b, H b ≤ 1) ∧
      (∀ b : Drift, ∀ y ∈ openSquare x 1,
        ENNReal.ofReal (exitProb (Metric.ball y (i * K ^ 2)) a b K y) ≤ H b) ∧
      ∫⁻ b, H b ∂μ ≤ ENNReal.ofReal (max C 1 * Real.exp (-(c * i))) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · refine ⟨fun _ => 1, measurable_const, fun _ => le_rfl, fun b y _ => ?_, ?_⟩
      · rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((hO _ _ a K b Metric.isOpen_ball Metric.isOpen_ball le_rfl
          hK0 b.measurable_coe b.norm_value_le).2.1 y).2.2.2
      · simp
    · have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
      obtain ⟨F, h1, h2, h3, h4⟩ := hE μ a σ ha hσ hμ hanch K (i * K ^ 2) x hK
        (one_le_mul_of_one_le_of_one_le hi' hK2)
      refine ⟨F, h1, h2, h3, h4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have e : c * (i * K ^ 2) / K ^ 2 = c * i := by field_simp
      rw [e]
      gcongr
      exact le_max_left _ _
  choose H hHm hH1 hH hHE using hex
  set G : Drift → ℝ≥0∞ := fun b => ∑' i : ℕ, ((i : ℝ≥0∞) + 1) ^ n * H i b with hG
  have hGm : Measurable G := Measurable.tsum fun i => (hHm i).const_mul _
  refine ⟨fun b => ENNReal.ofReal (K ^ 2) ^ n * G b, hGm.const_mul _, fun b y hy => ?_, ?_⟩
  · refine (lintegral_pow_le (L := K ^ 2) (by positivity) y n).trans ?_
    simp only [hG]
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    have e : ENNReal.ofReal (((i : ℝ) + 1) * K ^ 2) =
        ((i : ℝ≥0∞) + 1) * ENNReal.ofReal (K ^ 2) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [e, mul_pow, mul_comm (((i : ℝ≥0∞) + 1) ^ n), mul_assoc]
    gcongr
    exact (resolventLaw_compl_ball_le hS hO hK0 b.measurable_coe b.norm_value_le y _).trans
      (hH i b y hy)
  · have hGW : ∫⁻ b, G b ^ m ∂μ ≤ ENNReal.ofReal (max W.toReal 1) := by
      rcases eq_or_ne m 0 with h0 | h0
      · simp [h0]
      · calc _ ≤ ∫⁻ b, (∑' i : ℕ, (((i : ℝ≥0∞) + 1) ^ 2)⁻¹) ^ m *
              ∑' i : ℕ, ((i : ℝ≥0∞) + 1) ^ ((n + 2) * m) * H i b ∂μ :=
              lintegral_mono fun b => tsum_pow_le (fun i => H i b) (fun i => hH1 i b) n h0
          _ = (∑' i : ℕ, (((i : ℝ≥0∞) + 1) ^ 2)⁻¹) ^ m *
              ∑' i : ℕ, ((i : ℝ≥0∞) + 1) ^ ((n + 2) * m) * ∫⁻ b, H i b ∂μ := by
              rw [lintegral_const_mul _ (Measurable.tsum fun i => (hHm i).const_mul _),
                lintegral_tsum fun i => ((hHm i).const_mul _).aemeasurable]
              simp only [lintegral_const_mul _ (hHm _)]
          _ ≤ W := by rw [hW]; gcongr; exact hHE _
          _ ≤ _ := by
              exact (ENNReal.ofReal_toReal hWt).ge.trans
                (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    simp only [mul_pow]
    rw [lintegral_const_mul _ (hGm.pow_const m), mul_comm,
      ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' hGW (le_of_eq ?_)
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 1; ring

end PlanarDrift

end
