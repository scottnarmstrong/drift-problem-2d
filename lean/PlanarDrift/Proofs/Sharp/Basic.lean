module

public import PlanarDrift.Statements.Sharp.Test
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Facts which several parts of Section 13 use: the powers of two, the lemma of Borel and Cantelli
for sets with bounds for large `n`, the number of the tiles, and test functions as fields of the
class `C_c^4`. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace PlanarDrift.SharpBasic

/-- The powers of two tend to infinity. -/
lemma tendsto_two_pow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt one_lt_two

/-- The lemma of Borel and Cantelli for bounds which hold for large `n`. -/
lemma ae_eventually_notMem_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Set Ω} {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ n, 0 ≤ f n)
    (h : ∀ᶠ n in atTop, μ (E n) ≤ ENNReal.ofReal (f n)) : ∀ᵐ b ∂μ, ∀ᶠ n in atTop, b ∉ E n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hs := (summable_nat_add_iff N).2 hf
  have h1 : ∑' n, μ (E (n + N)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => hN (n + N) (by lia))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hf0 _) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem h1] with b hb
  obtain ⟨m, hm⟩ := eventually_atTop.1 hb
  refine eventually_atTop.2 ⟨m + N, fun n hn => ?_⟩
  have := hm (n - N) (by lia)
  rwa [Nat.sub_add_cancel (by lia)] at this

/-- The number of the tiles. -/
lemma card_tileBox (m : ℕ) : (tileBox m).card = (2 * m + 1) ^ 2 := by
  have : (Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
    rw [Int.card_Icc]
    omega
  simp [tileBox, Fintype.card_piFinset, this]

/-- A smooth test function times a constant vector is of the class `C_c^4` of a ball. -/
lemma exists_isCkTest {φ : Plane → ℝ} (hφ : IsTest univ φ) (p : Plane) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧ IsCkTest 4 1 (Metric.ball 0 ρ) B fun x => φ x • p := by
  have hc : HasCompactSupport fun x => φ x • p := hφ.compact.smul_right
  have hd : ContDiff ℝ 4 fun x => φ x • p :=
    (contDiff_infty.1 hφ.contDiff 4).smul contDiff_const
  obtain ⟨ρ, hρ⟩ := hc.isCompact.isBounded.subset_ball 0
  have h1 (i : ℕ) : ∃ B : ℝ, i ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ i (fun x => φ x • p) x‖ ≤ B := by
    by_cases hi : i ≤ 4
    · obtain ⟨B, hB⟩ := (hd.continuous_iteratedFDeriv
        (by exact_mod_cast hi)).bounded_above_of_compact_support (hc.iteratedFDeriv i)
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose B hB using h1
  refine ⟨max ρ 1, ∑ i ∈ Finset.range 5, |B i|, by positivity, by positivity, hd, hc,
    hρ.trans (Metric.ball_subset_ball (le_max_left _ _)), fun j hj x => ?_⟩
  rw [one_pow, one_mul]
  exact (hB j hj x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))))

end PlanarDrift.SharpBasic
