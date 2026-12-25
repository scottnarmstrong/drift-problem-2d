module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! For `Drift.GoodAbove` (§4.6): the random length `X`, the supremum of `4` and of the
numbers `2 · 2ⁿ` for which a bad event `B n` occurs, and its tail if `ℙ[B n] ≤ K n^{-101}` for
`n ≥ 2`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.GoodAbove

private lemma inv_pow_le {a m : ℝ} (hm : 2 ≤ m) (ha : m ≤ a) :
    1 / a ^ 101 ≤ 1 / m ^ 99 * (1 / (a - 1) - 1 / a) := by
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have h1 : 1 / a ^ 101 = 1 / a ^ 99 * (1 / a ^ 2) := by
    rw [one_div_mul_one_div, ← pow_add]
  have h2 : 1 / a ^ 2 ≤ 1 / (a - 1) - 1 / a := by
    rw [div_sub_div _ _ ha1.ne' ha0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [ha0]
  rw [h1]
  gcongr

/-- `∑_{k < N} (m + k)^{-101} ≤ 2 m^{-100}`. -/
theorem sum_inv_pow_le {m : ℕ} (hm : 2 ≤ m) (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / ((m + k : ℕ) : ℝ) ^ 101 ≤ 2 / (m : ℝ) ^ 100 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have key : ∑ k ∈ Finset.range N, 1 / ((m + k : ℕ) : ℝ) ^ 101 ≤
      1 / (m : ℝ) ^ 99 * (1 / ((m : ℝ) - 1) - 1 / (((m + N : ℕ) : ℝ) - 1)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h := inv_pow_le hm2 (a := ((m + N : ℕ) : ℝ)) (by exact_mod_cast Nat.le_add_right m N)
      have e : ((m + (N + 1) : ℕ) : ℝ) - 1 = ((m + N : ℕ) : ℝ) := by push_cast; ring
      rw [e]
      rw [mul_sub] at ih h ⊢
      linarith only [ih, h]
  have h1 : (0 : ℝ) ≤ 1 / (((m + N : ℕ) : ℝ) - 1) := by
    have : (m : ℝ) ≤ ((m + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m N
    exact one_div_nonneg.2 (by linarith)
  have h2 : 1 / ((m : ℝ) - 1) ≤ 2 / m := by
    rw [div_le_div_iff₀ (by linarith) hm0]; linarith
  calc _ ≤ _ := key
    _ ≤ 1 / (m : ℝ) ^ 99 * (2 / m) := by gcongr; linarith
    _ = 2 / (m : ℝ) ^ 100 := by rw [one_div_mul_eq_div, div_div, ← pow_succ']

/-- §4.6: the length above which no bad event occurs, with its tail. -/
theorem exists_length {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℕ → Set Ω} {K : ℝ}
    (hB : ∀ n, MeasurableSet (B n)) (hK : 0 ≤ K)
    (h : ∀ n : ℕ, 2 ≤ n → μ (B n) ≤ ENNReal.ofReal (K / (n : ℝ) ^ 101)) :
    ∃ X : Ω → ℝ≥0∞, Measurable X ∧ (∀ ω, 4 ≤ X ω) ∧
      (∀ R : ℝ, 4 ≤ R → μ {ω | ENNReal.ofReal R < X ω} ≤
        ENNReal.ofReal (2 ^ 101 * K / Real.log R ^ 100)) ∧
      ∀ ω n, ω ∈ B n → ENNReal.ofReal (2 * 2 ^ n) ≤ X ω := by
  refine ⟨fun ω => 4 ⊔ ⨆ n, (B n).indicator (fun _ => ENNReal.ofReal (2 * 2 ^ n)) ω,
    measurable_const.max (.iSup fun n => measurable_const.indicator (hB n)),
    fun ω => le_sup_left, fun R hR => ?_, fun ω n hn => ?_⟩
  · obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ R) one_lt_two
    have hm : 2 ≤ m := by
      have h1 : (2 : ℝ) ^ 2 < 2 ^ (m + 1) := by linarith
      have h2 := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 h1
      omega
    have hm0 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog0 : 0 < Real.log R := Real.log_pos (by linarith)
    have hlog : Real.log R / 2 ≤ m := by
      have h1 := Real.log_le_log (by linarith) hm2.le
      rw [Real.log_pow, Nat.cast_add_one] at h1
      have h2 : ((m : ℝ) + 1) * Real.log 2 ≤ (m + 1) * 1 := by
        gcongr; exact Real.log_two_lt_d9.le.trans (by norm_num)
      linarith
    have hsub : {ω | ENNReal.ofReal R <
        4 ⊔ ⨆ n, (B n).indicator (fun _ => ENNReal.ofReal (2 * 2 ^ n)) ω} ⊆
        ⋃ k, B (m + k) := by
      intro ω hω
      rcases lt_sup_iff.1 (mem_ofPred_eq ▸ hω) with h1 | h1
      · rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp] at h1
        exact absurd h1 (not_lt.2 (ENNReal.ofReal_le_ofReal hR))
      · obtain ⟨n, hn⟩ := lt_iSup_iff.1 h1
        by_cases hb : ω ∈ B n
        · rw [indicator_of_mem hb] at hn
          have h3 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hn
          have h4 : (2 : ℝ) ^ m < 2 ^ (n + 1) := by rw [pow_succ']; linarith
          have h5 := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 h4
          refine mem_iUnion.2 ⟨n - m, ?_⟩
          rwa [Nat.add_sub_cancel' (by omega)]
        · rw [indicator_of_notMem hb] at hn
          exact absurd hn (not_lt.2 zero_le)
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    calc _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal (K * (1 / ((m + k : ℕ) : ℝ) ^ 101)) :=
          Finset.sum_le_sum fun k _ => by
            rw [mul_one_div]; exact h (m + k) (by omega)
      _ = ENNReal.ofReal (K * ∑ k ∈ Finset.range N, 1 / ((m + k : ℕ) : ℝ) ^ 101) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ K * (2 / (m : ℝ) ^ 100) := by gcongr; exact sum_inv_pow_le hm N
            _ ≤ K * (2 / (Real.log R / 2) ^ 100) := by gcongr
            _ = _ := by rw [div_pow, div_div_eq_mul_div, ← pow_succ', mul_comm K,
                          div_mul_eq_mul_div]
  · refine le_sup_of_le_right (le_iSup_of_le n ?_)
    rw [indicator_of_mem hn]

end PlanarDrift.GoodAbove
