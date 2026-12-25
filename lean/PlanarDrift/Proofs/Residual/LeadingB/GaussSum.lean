module

public import PlanarDrift.Proofs.Bg.Lattice.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Lemma 11.9, §11.4: the sums over all dyadic lengths, all points of the lattices and all
test functions. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.LeadingB

/-- `∑_m (1+|m|)⁻⁵ < ∞`. -/
lemma summable_five : Summable fun m : (Fin 2 → ℤ) × Bool => ((1 + ‖latticePoint m.1‖) ^ 5)⁻¹ := by
  have h1 : Summable fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
    have h1 : Summable fun k : ℤ => 1 / (k : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (h1.add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable)
    by_cases hk : k = 0
    · simp [hk]
    · have h2 : 0 < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk)
      simp only [hk, ite_false, add_zero, one_div]
      rw [← sq_abs (k : ℝ)]
      gcongr
      linarith
  have h2 := (finTwoArrowEquiv ℤ).summable_iff.2
    (h1.mul_of_nonneg h1 (fun _ => by positivity) fun _ => by positivity)
  have h3 : Summable fun m : Fin 2 → ℤ => ((1 + ‖latticePoint m‖) ^ 5)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h2
    have a (i : Fin 2) : |(n i : ℝ)| ≤ ‖latticePoint n‖ := PiLp.norm_apply_le (latticePoint n) i
    simp only [Function.comp_apply, finTwoArrowEquiv_apply]
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have b : (1 : ℝ) ≤ 1 + ‖latticePoint n‖ := by linarith [norm_nonneg (latticePoint n)]
    calc (1 + |(n 0 : ℝ)|) ^ 2 * (1 + |(n 1 : ℝ)|) ^ 2 ≤
          (1 + ‖latticePoint n‖) ^ 2 * (1 + ‖latticePoint n‖) ^ 2 := by
          gcongr
          · exact a 0
          · exact a 1
      _ = (1 + ‖latticePoint n‖) ^ 4 := by ring
      _ ≤ _ := pow_le_pow_right₀ b (by norm_num)
  have h4 := h3.mul_of_nonneg (hasSum_fintype fun _ : Bool => (1 : ℝ)).summable
    (fun _ => by positivity) fun _ => zero_le_one
  simpa using h4

/-- The indices of the bad events: length, lattice point, test function, component. -/
abbrev Ind : Type := ℕ × (Fin 2 → ℤ) × ((Fin 2 → ℤ) × Bool) × Fin 2

/-- `j + |x'| + |m|`. -/
@[expose] noncomputable def size (p : Ind) : ℝ :=
  p.1 + (1 / 2 : ℝ) ^ p.1 / 4 * ‖latticePoint p.2.1‖ + ‖latticePoint p.2.2.1.1‖

lemma size_nonneg (p : Ind) : 0 ≤ size p := by unfold size; positivity

lemma tsum_exp_size_lt_top : ∑' p : Ind, ENNReal.ofReal (Real.exp (-(4 * size p))) < ∞ := by
  obtain ⟨C, hC⟩ := Bg.LatticeSum.proof 1 one_pos
  have hk (j : ℕ) : ∑' k : Fin 2 → ℤ, ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) ^ j *
      ‖latticePoint k‖))) ≤ ENNReal.ofReal (C * (2 ^ j) ^ 2) := by
    obtain ⟨h1, h2⟩ := hC (2 ^ j) 0 (one_le_pow₀ one_le_two)
    have e (k : Fin 2 → ℤ) : Real.exp (-((1 / 2 : ℝ) ^ j * ‖latticePoint k‖)) =
        Bg.weight 0 1 (2 ^ j) k := by
      rw [Bg.weight, pow_zero, div_one, one_div, inv_pow]
      congr 2
      rw [one_mul, inv_mul_eq_div]
    simp only [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by rw [← e]; positivity) h1]
    exact ENNReal.ofReal_le_ofReal h2
  have hm : ∑' q : ((Fin 2 → ℤ) × Bool) × Fin 2,
      ENNReal.ofReal (Real.exp (-(4 * ‖latticePoint q.1.1‖))) < ∞ := by
    have h0 : ∑' k : Fin 2 → ℤ, ENNReal.ofReal (Real.exp (-(4 * ‖latticePoint k‖))) < ∞ := by
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 ?_)) ((hk 0).trans_lt ENNReal.ofReal_lt_top)
      rw [pow_zero, one_mul]
      linarith [norm_nonneg (latticePoint k)]
    rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    simp only [tsum_fintype, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) h0)
  have e (p : Ind) : ENNReal.ofReal (Real.exp (-(4 * size p))) =
      ENNReal.ofReal (Real.exp (-(4 * p.1))) * (ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) ^ p.1 *
        ‖latticePoint p.2.1‖))) * ENNReal.ofReal (Real.exp (-(4 * ‖latticePoint p.2.2.1.1‖)))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    rw [size]; ring
  simp only [e]
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left]
  have e2 (j : ℕ) : ∑' q : (Fin 2 → ℤ) × ((Fin 2 → ℤ) × Bool) × Fin 2,
      ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) ^ j * ‖latticePoint q.1‖))) *
        ENNReal.ofReal (Real.exp (-(4 * ‖latticePoint q.2.1.1‖))) =
      (∑' k : Fin 2 → ℤ, ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) ^ j * ‖latticePoint k‖)))) *
        ∑' q : ((Fin 2 → ℤ) × Bool) × Fin 2,
          ENNReal.ofReal (Real.exp (-(4 * ‖latticePoint q.1.1‖))) := by
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  simp only [e2, ← mul_assoc]
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ hm
  have hj (j : ℕ) : ENNReal.ofReal (Real.exp (-(4 * j))) * ∑' k : Fin 2 → ℤ,
      ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) ^ j * ‖latticePoint k‖))) ≤
        ENNReal.ofReal (|C| * (1 / 2) ^ j) := by
    refine (mul_le_mul_right (hk j) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (-(4 * j)) = (Real.exp (-4)) ^ j := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (-4) ≤ 1 / 8 := by
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h5 : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ two_pos.le h3 4
      rw [Real.exp_neg, h4, one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    calc _ ≤ (1 / 8 : ℝ) ^ j * (|C| * (2 ^ j) ^ 2) := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C)
            (sq_nonneg _)) (pow_nonneg (Real.exp_pos _).le j) |>.trans (by gcongr)
      _ = |C| * ((1 / 8 : ℝ) * 2 ^ 2) ^ j := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2]; ring
      _ = _ := by norm_num
  refine (ENNReal.tsum_le_tsum hj).trans_lt ?_
  have h6 : Summable fun j : ℕ => |C| * (1 / 2 : ℝ) ^ j := summable_geometric_two.mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) h6]
  exact ENNReal.ofReal_lt_top

/-- The union bound, §11.4. -/
lemma exists_union_bound (Cb : ℝ) : ∃ W : ℝ, 0 ≤ W ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (bad : Ind → Set Ω) (E : ℝ), 0 ≤ E →
    (∀ p, μ (bad p) ≤ ENNReal.ofReal (|Cb| * E * Real.exp (-(4 * size p)))) →
    μ (⋃ p, bad p) ≤ ENNReal.ofReal (W * E) := by
  refine ⟨|Cb| * (∑' p : Ind, ENNReal.ofReal (Real.exp (-(4 * size p)))).toReal, by positivity,
    fun μ bad E hE h => ?_⟩
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum h).trans_eq ?_)
  have e (p : Ind) : ENNReal.ofReal (|Cb| * E * Real.exp (-(4 * size p))) =
      ENNReal.ofReal (|Cb| * E) * ENNReal.ofReal (Real.exp (-(4 * size p))) :=
    ENNReal.ofReal_mul (by positivity)
  simp only [e]
  rw [ENNReal.tsum_mul_left, mul_right_comm, ENNReal.ofReal_mul (by positivity : 0 ≤ |Cb| * E),
    ENNReal.ofReal_toReal tsum_exp_size_lt_top.ne]

/-- The exponent in (11.12) for `λ = K (T + s)`, §11.4. -/
lemma exp_split {c K T s w : ℝ} (hc : 0 < c) (hK : 1 ≤ K) (hcK : 4 ≤ c * K) (hT : 1 ≤ T)
    (hs : 0 ≤ s) (hw : 1 ≤ w) :
    Real.exp (-(c * min ((K * (T + s)) ^ 2) (w * (K * (T + s))))) ≤
      (Real.exp (-(c * T ^ 2)) + Real.exp (-(c * K * w))) * Real.exp (-(4 * s)) := by
  rw [add_mul, ← Real.exp_add, ← Real.exp_add]
  rcases min_cases ((K * (T + s)) ^ 2) (w * (K * (T + s))) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 : T ^ 2 + s ≤ (T + s) ^ 2 := by nlinarith
    have h2 : K * (T ^ 2 + s) ≤ K ^ 2 * (T + s) ^ 2 := by
      have : K ≤ K ^ 2 := by nlinarith
      gcongr
    have h3 : T ^ 2 + K * s ≤ K ^ 2 * (T + s) ^ 2 := by nlinarith [sq_nonneg T]
    have h4 := mul_le_mul_of_nonneg_left h3 hc.le
    have h5 := mul_le_mul_of_nonneg_right hcK hs
    rw [mul_pow]
    linarith
  · refine le_add_of_nonneg_of_le (by positivity) (Real.exp_le_exp.2 ?_)
    have h1 : w + s ≤ w * (T + s) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c * K)
    have h5 := mul_le_mul_of_nonneg_right hcK hs
    linarith

end PlanarDrift.LeadingB
