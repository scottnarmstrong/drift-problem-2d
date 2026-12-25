module

public import PlanarDrift.Defs.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The one summation behind `b.hs.steps` and (6.16) (§6.3;
): a test of Schur for the kernel `3^{s d} min(1, 3^{-d/2})`, `d = i - j`,
which is summable for `0 < s < 1/2`. All sums are in `[0, ∞]`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace PlanarDrift.NormsGrid

/-- The kernel. -/
@[expose] noncomputable def kern (s : ℝ) (d : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((3 : ℝ) ^ (s * d) * min 1 ((3 : ℝ) ^ (-(d : ℝ) / 2)))

/-- The sum of the kernel. -/
@[expose] noncomputable def kernSum (s : ℝ) : ℝ≥0∞ := ∑' d : ℤ, kern s d

lemma kernSum_ne_top {s : ℝ} (hs : 0 < s) (hs' : s < 1 / 2) : kernSum s ≠ ∞ := by
  set r : ℝ := max ((3 : ℝ) ^ (-(1 / 2 - s))) ((3 : ℝ) ^ (-s)) with hr
  have hr0 : 0 ≤ r := le_max_of_le_left (by positivity)
  have hr1 : r < 1 := max_lt (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hsum : Summable fun d : ℤ => r ^ d.natAbs := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa using summable_geometric_of_lt_one hr0 hr1
    · simpa using summable_geometric_of_lt_one hr0 hr1
  have hle : ∀ d : ℤ, kern s d ≤ ENNReal.ofReal (r ^ d.natAbs) := by
    intro d
    refine ENNReal.ofReal_le_ofReal ?_
    have key : ∀ (a : ℝ) (m : ℕ), (3 : ℝ) ^ (-a) ≤ r →
        (3 : ℝ) ^ (-(a * m)) ≤ r ^ m := by
      intro a m h
      rw [← neg_mul, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) h m
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg d
    · rw [Int.natAbs_natCast]
      refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
      rw [← Real.rpow_add (by norm_num)]
      refine le_trans (le_of_eq ?_) (key (1 / 2 - s) m (le_max_left _ _))
      congr 1
      push_cast
      ring
    · rw [Int.natAbs_neg, Int.natAbs_natCast]
      refine le_trans (mul_le_of_le_one_right (by positivity) (min_le_left _ _)) ?_
      refine le_trans (le_of_eq ?_) (key s m (le_max_right _ _))
      congr 1
      push_cast
      ring
  exact ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hle)

/-- The inequality of Cauchy and Schwarz for series with weights. -/
lemma sq_tsum_mul_le (κ b : ℕ → ℝ≥0∞) :
    (∑' n, κ n * b n) ^ 2 ≤ (∑' n, κ n) * ∑' n, κ n * b n ^ 2 := by
  have half : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℕ)
    (p := 2) (q := 2) (by exact Real.HolderConjugate.two_two)
    (f := fun n => κ n ^ (1 / 2 : ℝ)) (g := fun n => κ n ^ (1 / 2 : ℝ) * b n)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have e1 : ∀ n, κ n ^ (1 / 2 : ℝ) * (κ n ^ (1 / 2 : ℝ) * b n) = κ n * b n := fun n => by
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ n, (κ n ^ (1 / 2 : ℝ) * b n) ^ (2 : ℝ) = κ n * b n ^ 2 := fun n => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), half, ENNReal.rpow_two]
  simp only [Pi.mul_apply, lintegral_count, e1, e2, half] at h
  have h2 := pow_le_pow_left' h 2
  rw [mul_pow] at h2
  have sq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_two, half]
  rwa [sq, sq] at h2

/-- **The test of Schur** for the kernel. -/
lemma tsum_sq_kern_le (s : ℝ) (M : ℕ) (b : ℕ → ℝ≥0∞) :
    ∑' j : ℕ, (∑' n : ℕ, kern s ((j : ℤ) + M - n) * b n) ^ 2 ≤
      kernSum s ^ 2 * ∑' n, b n ^ 2 := by
  have row : ∀ j : ℕ, ∑' n : ℕ, kern s ((j : ℤ) + M - n) ≤ kernSum s := fun j =>
    ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => (j : ℤ) + M - n)
      (fun a a' h => by
        have h' : (j : ℤ) + M - a = (j : ℤ) + M - a' := h
        omega) _
  have col : ∀ n : ℕ, ∑' j : ℕ, kern s ((j : ℤ) + M - n) ≤ kernSum s := fun n =>
    ENNReal.tsum_comp_le_tsum_of_injective (f := fun j : ℕ => (j : ℤ) + M - n)
      (fun a a' h => by
        have h' : (a : ℤ) + M - n = (a' : ℤ) + M - n := h
        omega) _
  calc _ ≤ ∑' j : ℕ, kernSum s * ∑' n : ℕ, kern s ((j : ℤ) + M - n) * b n ^ 2 :=
        ENNReal.tsum_le_tsum fun j =>
          (sq_tsum_mul_le _ b).trans (mul_le_mul' (row j) le_rfl)
    _ = kernSum s * ∑' n : ℕ, (∑' j : ℕ, kern s ((j : ℤ) + M - n)) * b n ^ 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
        simp only [ENNReal.tsum_mul_right]
    _ ≤ kernSum s * ∑' n : ℕ, kernSum s * b n ^ 2 :=
        mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun n => mul_le_mul' (col n) le_rfl)
    _ = _ := by rw [ENNReal.tsum_mul_left, ← mul_assoc, sq]

/-- The test of Schur, with the weights `3^{2 s j}`. -/
lemma tsum_weight_le (s : ℝ) (M : ℕ) (a : ℕ → ℝ≥0∞) :
    ∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * j)) * (∑' n : ℕ,
        ENNReal.ofReal (min 1 ((3 : ℝ) ^ (-((j : ℝ) + M - n) / 2))) * a n) ^ 2 ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(2 * s * M))) * kernSum s ^ 2 *
        ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * n)) * a n ^ 2 := by
  set b : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((3 : ℝ) ^ (s * n)) * a n with hb
  have sqw : ∀ x : ℝ, ENNReal.ofReal ((3 : ℝ) ^ (2 * x)) =
      ENNReal.ofReal ((3 : ℝ) ^ x) ^ 2 := fun x => by
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast ((3 : ℝ) ^ x),
      ← Real.rpow_mul (by norm_num)]
    congr 2
    push_cast
    ring
  have term : ∀ j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * j)) * (∑' n : ℕ,
        ENNReal.ofReal (min 1 ((3 : ℝ) ^ (-((j : ℝ) + M - n) / 2))) * a n) ^ 2 =
      ENNReal.ofReal ((3 : ℝ) ^ (-(2 * s * M))) *
        (∑' n : ℕ, kern s ((j : ℤ) + M - n) * b n) ^ 2 := by
    intro j
    have e : -(2 * s * M) = 2 * (-(s * M)) := by ring
    have e' : 2 * s * j = 2 * (s * j) := by ring
    rw [e, e', sqw, sqw, ← mul_pow, ← mul_pow, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun n => ?_
    simp only [hb, kern, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h3 : (3 : ℝ) ^ (s * j) =
        (3 : ℝ) ^ (-(s * M)) * (3 : ℝ) ^ (s * (((j : ℤ) + M - n : ℤ) : ℝ)) *
          (3 : ℝ) ^ (s * n) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    rw [h3]
    push_cast
    ring
  have hsq : ∀ n, b n ^ 2 = ENNReal.ofReal ((3 : ℝ) ^ (2 * s * n)) * a n ^ 2 := fun n => by
    have e' : 2 * s * n = 2 * (s * n) := by ring
    rw [e', sqw, hb, mul_pow]
  simp only [term]
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (tsum_sq_kern_le s M b)).trans_eq ?_
  simp only [hsq, mul_assoc]

end PlanarDrift.NormsGrid
