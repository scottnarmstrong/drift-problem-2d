module

public import PlanarDrift.Statements.Model.Theorems
public import PlanarDrift.Statements.Elliptic.Gauge
public import PlanarDrift.Proofs.Excess.GoodAbove.Length
public import PlanarDrift.Proofs.Excess.GoodAbove.Grid

/-! Target `Drift.GoodAbove` (§4.6), Steps 2 and 3 of the proof of Theorem A, from
`Drift.OneScale` and the measurability of the norms, `Gauge.NormsMeasurable`: the random length `X`
above which every square with centre `0` is good. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace GoodAbove

lemma one_lt_log_four : 1 < Real.log 4 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have := Real.log_two_gt_d9
  push_cast
  linarith

/-- §4.6: the choice of `T`, with `T²` a multiple of `log log r`. -/
theorem exists_tail_parameter {c : ℝ} (hc : 0 < c) : ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 4 ≤ r →
    ∃ T : ℝ, 0 ≤ T ∧ 1 + T ≤ A * √(Real.log (Real.log r)) ∧
      Real.exp (-(c * T ^ 2)) = 1 / Real.log r ^ 101 := by
  have h0 : 0 < Real.log (Real.log 4) := Real.log_pos one_lt_log_four
  have hs0 : 0 < √(Real.log (Real.log 4)) := Real.sqrt_pos.2 h0
  refine ⟨1 / √(Real.log (Real.log 4)) + √(101 / c), by positivity, fun r hr => ?_⟩
  have h1 : Real.log 4 ≤ Real.log r := Real.log_le_log (by norm_num) hr
  have hl : 0 < Real.log r := by linarith [one_lt_log_four]
  have h2 : Real.log (Real.log 4) ≤ Real.log (Real.log r) :=
    Real.log_le_log (by linarith [one_lt_log_four]) h1
  refine ⟨√(101 / c) * √(Real.log (Real.log r)), by positivity, ?_, ?_⟩
  · rw [add_mul]
    gcongr
    rw [one_div_mul_eq_div, le_div_iff₀ hs0, one_mul]
    exact Real.sqrt_le_sqrt h2
  · rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (h0.le.trans h2), ← mul_assoc,
      mul_div_cancel₀ _ hc.ne', Real.exp_neg, one_div, ← Real.exp_log (pow_pos hl 101),
      Real.log_pow]
    norm_num

/-- `log log r / log r` for `r ≤ S < 2r`. -/
theorem sqrt_ratio_le {r S : ℝ} (hr : 4 ≤ r) (h1 : r ≤ S) (h2 : S < 2 * r) :
    √(Real.log (Real.log r) / Real.log r) ≤ 2 * √(Real.log (Real.log S) / Real.log S) := by
  have a1 : Real.log 4 ≤ Real.log r := Real.log_le_log (by norm_num) hr
  have hl : 1 < Real.log r := one_lt_log_four.trans_le a1
  have a2 : Real.log r ≤ Real.log S := Real.log_le_log (by linarith) h1
  have a3 : Real.log S ≤ 2 * Real.log r := by
    calc Real.log S ≤ Real.log (r ^ 2) := Real.log_le_log (by linarith) (by
          rw [sq]
          exact h2.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
      _ = _ := by rw [Real.log_pow]; norm_num
  have a4 : Real.log (Real.log r) ≤ Real.log (Real.log S) := Real.log_le_log (by linarith) a2
  have a5 : 0 < Real.log (Real.log r) := Real.log_pos hl
  have a6 : 0 < Real.log S := by linarith
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (div_nonneg (a5.le.trans a4) a6.le)]
  calc Real.log (Real.log r) / Real.log r ≤ Real.log (Real.log S) / (Real.log S / 2) := by
        gcongr
        · exact a5.le.trans a4
        · linarith
    _ = 2 * (Real.log (Real.log S) / Real.log S) := by field_simp
    _ ≤ _ := by
      have : 0 ≤ Real.log (Real.log S) / Real.log S := div_nonneg (a5.le.trans a4) a6.le
      linarith

/-- The square of side `S` is good if the two norms are small in the squares of the grid. -/
theorem isGoodAt_of_grid {μ : Measure Drift} {η r S K δ : ℝ} {b : Drift} (hr : 0 < r)
    (hrS : r ≤ S) (hS : S < 2 * r) (hK : 0 ≤ K) (hδ : 18 * K ≤ δ)
    (h : ∀ z ∈ gridIndex, residualNorm η r ((r / 2) • latticePoint z) b +
      gaugeExcess μ η r ((r / 2) • latticePoint z) r b ≤ ENNReal.ofReal K) :
    IsGoodAt μ η r δ 0 S b := by
  refine ⟨(holderNorm_le_of_grid hr hrS hS hK fun z hz => le_self_add.trans (h z hz)).trans
    (ENNReal.ofReal_le_ofReal hδ), fun z hz => ?_⟩
  obtain ⟨w, hw, e⟩ := lattice_mem_grid hr hS hz
  rw [e]
  exact (le_add_self.trans (h w hw)).trans (ENNReal.ofReal_le_ofReal (by linarith))

end GoodAbove

open GoodAbove

/-- §4.6: the random length above which the squares with centre `0` are good. -/
theorem Drift.GoodAbove.proof_of (hO : Drift.OneScale.Stmt) (hN : Gauge.NormsMeasurable.Stmt) :
    Drift.GoodAbove.Stmt := by
  intro μ _ Q hQ
  obtain ⟨P₀, hO⟩ := hO μ Q hQ
  refine ⟨P₀, fun Cst P hCst hP => ?_⟩
  obtain ⟨C, c, η₀, hC, hc, hη₀, hO⟩ := hO Cst P hCst hP
  obtain ⟨A, hA, hT⟩ := exists_tail_parameter hc
  set K : ℝ := 25 * (2 * C * 2 ^ 101) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨36 * (C * A), 2 ^ 101 * K, η₀, by positivity, hη₀, fun η hη hind => ?_⟩
  set θ : ℝ → ℝ := fun r => C * A * √(Real.log (Real.log r) / Real.log r) with hθ
  set Y : ℝ → (Fin 2 → ℤ) → Drift → ℝ≥0∞ := fun r z b =>
    residualNorm η r ((r / 2) • latticePoint z) b +
      gaugeExcess μ η r ((r / 2) • latticePoint z) r b with hY
  set B : ℕ → Set Drift := fun n =>
    ⋃ z ∈ gridIndex, {b | ENNReal.ofReal (θ (2 ^ n)) < Y (2 ^ n) z b} with hB
  have four_le : ∀ n : ℕ, 2 ≤ n → (4 : ℝ) ≤ 2 ^ n := fun n hn => by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ one_le_two hn
  have hBm : ∀ n, MeasurableSet (B n) := fun n => by
    refine Finset.measurableSet_biUnion _ fun z _ => measurableSet_lt measurable_const ?_
    have hr : (0 : ℝ) < 2 ^ n := by positivity
    obtain ⟨-, h1, -, h2⟩ := hN η (2 ^ n) hη.1.le hr ((2 ^ n / 2 : ℝ) • latticePoint z) (2 ^ n) hr
    exact h1.add (h2 _).2
  have hBμ : ∀ n : ℕ, 2 ≤ n → μ (B n) ≤ ENNReal.ofReal (K / (n : ℝ) ^ 101) := fun n hn => by
    have hr := four_le n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨T, hT0, hT1, hT2⟩ := hT _ hr
    have hl : (n : ℝ) / 2 ≤ Real.log (2 ^ n) := by
      rw [Real.log_pow, div_eq_mul_one_div]
      gcongr
      exact (by norm_num : (1 / 2 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
    have hl0 : 0 < Real.log (2 ^ n) := (half_pos hn0).trans_le hl
    have hθT : C * (1 + T) / √(Real.log (2 ^ n)) ≤ θ (2 ^ n) := by
      simp only [hθ]
      rw [Real.sqrt_div' _ hl0.le, mul_div_assoc', mul_assoc]
      gcongr
    have hone : ∀ z ∈ gridIndex, μ {b | ENNReal.ofReal (θ (2 ^ n)) < Y (2 ^ n) z b} ≤
        ENNReal.ofReal (2 * C * 2 ^ 101 / (n : ℝ) ^ 101) := fun z _ => by
      refine (measure_mono fun b hb => (ENNReal.ofReal_le_ofReal hθT).trans_lt hb).trans
        ((hO η hη hind _ hr _ T hT0).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [hT2]
      calc C * (1 / Real.log (2 ^ n) ^ 101) + C / Real.log (2 ^ n) ^ 101 =
            2 * C / Real.log (2 ^ n) ^ 101 := by ring
        _ ≤ 2 * C / ((n : ℝ) / 2) ^ 101 := by gcongr
        _ = _ := by rw [div_pow, div_div_eq_mul_div]
    calc μ (B n) ≤ ∑ z ∈ gridIndex, μ {b | ENNReal.ofReal (θ (2 ^ n)) < Y (2 ^ n) z b} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ gridIndex, ENNReal.ofReal (2 * C * 2 ^ 101 / (n : ℝ) ^ 101) :=
          Finset.sum_le_sum hone
      _ = ENNReal.ofReal (K / (n : ℝ) ^ 101) := by
          rw [Finset.sum_const, card_gridIndex, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, hK,
            mul_div_assoc']
          norm_num
  obtain ⟨X, hX1, hX2, hX3, hX4⟩ := exists_length hBm hK0 hBμ
  refine ⟨X, hX1, hX2, hX3, fun b S hS => ?_⟩
  have hS4 : 4 ≤ S := by
    have h := (hX2 b).trans hS
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp] at h
    exact (ENNReal.ofReal_le_ofReal_iff' .. |>.1 h).resolve_right (by norm_num)
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ S) one_lt_two
  have hn : 2 ≤ n := by
    have h1 : (2 : ℝ) ^ 2 < 2 ^ (n + 1) := by linarith
    have h2 := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 h1
    omega
  rw [pow_succ'] at hn2
  have hr := four_le n hn
  refine ⟨n, hr, hn1, hn2, fun δ _ _ hδ => ?_⟩
  have hbB : b ∉ B n := fun hb => by
    have h := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 ((hX4 b n hb).trans hS)
    linarith
  have hCA : 0 < C * A := mul_pos hC hA
  refine isGoodAt_of_grid (K := θ (2 ^ n)) (by positivity) hn1 hn2 (by positivity) ?_
    fun z hz => ?_
  · refine le_trans ?_ hδ
    calc 18 * θ (2 ^ n) ≤ 18 * (C * A * (2 * √(Real.log (Real.log S) / Real.log S))) := by
          simp only [hθ]
          gcongr
          exact sqrt_ratio_le hr hn1 hn2
      _ = _ := by ring
  · by_contra hcon
    exact hbB (mem_iUnion₂.2 ⟨z, hz, not_le.1 hcon⟩)

end PlanarDrift
