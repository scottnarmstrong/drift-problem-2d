module

public import PlanarDrift.Proofs.Flow.Series.Weights

/-! The weights of `Statements/Bg/Lattice.lean`, with the exponents `1/4` of the free bond and
`1/10` of the mean bond, for the proofs of `Statements/Flow/Bonds.lean`. -/

public section

open PlanarDrift.LatticeBg (weightSum_nonneg)
open PlanarDrift.FlowSeries (latticePoint_sub)

namespace PlanarDrift.FlowBonds

theorem weight_pos (a : ℕ) (κ M : ℝ) (x : Fin 2 → ℤ) : 0 < Bg.weight a κ M x := by
  unfold Bg.weight; positivity

theorem weight_nonneg (a : ℕ) (κ M : ℝ) (x : Fin 2 → ℤ) : 0 ≤ Bg.weight a κ M x :=
  (weight_pos a κ M x).le

theorem weight_mono {a a' : ℕ} {κ κ' M M' : ℝ} (ha : a' ≤ a) (h0 : 0 ≤ κ') (hκ : κ' ≤ κ)
    (hM : 0 < M) (hM' : M ≤ M') (x : Fin 2 → ℤ) : Bg.weight a κ M x ≤ Bg.weight a' κ' M' x := by
  have hn := norm_nonneg (latticePoint x)
  have h1 : κ' * ‖latticePoint x‖ / M' ≤ κ * ‖latticePoint x‖ / M := by
    have : 0 ≤ κ := h0.trans hκ
    gcongr
  unfold Bg.weight
  gcongr
  linarith

theorem weight_le_one {a : ℕ} {κ M : ℝ} (hκ : 0 ≤ κ) (hM : 0 < M) (x : Fin 2 → ℤ) :
    Bg.weight a κ M x ≤ 1 := by
  unfold Bg.weight
  refine div_le_one_of_le₀ ?_ (by positivity)
  refine (Real.exp_le_one_iff.2 ?_).trans (one_le_pow₀ (by linarith [norm_nonneg (latticePoint x)]))
  rw [neg_nonpos]; positivity

/-- One factor `1 + |x|`. -/
theorem mul_weight_succ (a : ℕ) (κ M : ℝ) (x : Fin 2 → ℤ) :
    (1 + ‖latticePoint x‖) * Bg.weight (a + 1) κ M x = Bg.weight a κ M x := by
  have hn := norm_nonneg (latticePoint x)
  unfold Bg.weight
  field_simp
  ring

theorem latticePoint_neg (x : Fin 2 → ℤ) : latticePoint (-x) = -latticePoint x := by
  ext i; simp [latticePoint]

theorem abs_int_le (x : Fin 2 → ℤ) (i : Fin 2) : |(x i : ℝ)| ≤ ‖latticePoint x‖ := by
  simpa [latticePoint, Real.norm_eq_abs] using PiLp.norm_apply_le (latticePoint x) i

/-- The growth of `1 + |y|` in terms of `x` and `x - y`. -/
theorem one_add_norm_le (x y : Fin 2 → ℤ) :
    1 + ‖latticePoint y‖ ≤ (1 + ‖latticePoint x‖) + (1 + ‖latticePoint (x - y)‖) := by
  have h : latticePoint y = latticePoint x - latticePoint (x - y) := by
    rw [latticePoint_sub]; abel
  have h2 := norm_sub_le (latticePoint x) (latticePoint (x - y))
  rw [← h] at h2
  linarith

theorem one_add_norm_sub_le (x y : Fin 2 → ℤ) :
    1 + ‖latticePoint (x - y)‖ ≤ (1 + ‖latticePoint x‖) + (1 + ‖latticePoint y‖) := by
  rw [latticePoint_sub]
  linarith [norm_sub_le (latticePoint x) (latticePoint y)]

/-- The property of the constant of `Bg.LatticeConv.Stmt` for the exponents `1/4` and `1/10`. -/
structure ConvConst (C₀ : ℝ) : Prop where
  one_le : 1 ≤ C₀
  summable : ∀ (M : ℝ) (x : Fin 2 → ℤ) (a b : ℕ), 1 ≤ M → a ≤ 2 → b ≤ 2 →
    Summable fun y => Bg.weight a (1 / 4) M (x - y) * Bg.weight b (1 / 10) M y
  le : ∀ (M : ℝ) (x : Fin 2 → ℤ) (a b : ℕ), 1 ≤ M → a ≤ 2 → b ≤ 2 →
    ∑' y, Bg.weight a (1 / 4) M (x - y) * Bg.weight b (1 / 10) M y ≤
      C₀ * Bg.weightSum M (max a b) * Bg.weight (min a b) (1 / 10) M x
  summable_one : ∀ (M : ℝ) (a : ℕ), 1 ≤ M → Summable (Bg.weight a (1 / 10) M)
  sum_le : ∀ (M : ℝ) (a : ℕ), 1 ≤ M →
    ∑' y, Bg.weight a (1 / 10) M y ≤ C₀ * Bg.weightSum M a

theorem exists_convConst : ∃ C₀, ConvConst C₀ := by
  obtain ⟨C, hC⟩ := Bg.LatticeConv.proof (1 / 4) (by norm_num)
  obtain ⟨C', hC'⟩ := Bg.LatticeSum.proof (1 / 10) (by norm_num)
  refine ⟨max 1 (max C C'), le_max_left _ _, fun M x a b hM ha hb => ?_, fun M x a b hM ha hb => ?_,
    fun M a hM => (hC' M a hM).1, fun M a hM => ?_⟩
  · exact ((hC M (1 / 10) x hM (by norm_num) (by norm_num)).1 a b ha hb).1
  · refine ((hC M (1 / 10) x hM (by norm_num) (by norm_num)).1 a b ha hb).2.trans ?_
    have := weightSum_nonneg hM (max a b)
    have := weight_nonneg (min a b) (1 / 10) M x
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  · refine (hC' M a hM).2.trans ?_
    have := weightSum_nonneg hM a
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)

/-- `(1+|x|)^j` times a weight is still summable. -/
theorem summable_mul_weight {M : ℝ} (hM : 1 ≤ M) (a : ℕ) :
    Summable fun x => (1 + ‖latticePoint x‖) * Bg.weight a (1 / 10) M x := by
  cases a with
  | succ a =>
    obtain ⟨C, hC⟩ := Bg.LatticeSum.proof (1 / 10) (by norm_num)
    simpa only [mul_weight_succ] using (hC M a hM).1
  | zero =>
    obtain ⟨C, hC⟩ := Bg.LatticeSum.proof (1 / 20) (by norm_num)
    refine Summable.of_nonneg_of_le (fun x => mul_nonneg (by positivity) (weight_nonneg _ _ _ x))
      (fun x => ?_) ((hC M 0 hM).1.mul_left (20 * M))
    have hM0 : 0 < M := by linarith
    set t := ‖latticePoint x‖
    have ht : 0 ≤ t := norm_nonneg _
    have h1 : 1 + t ≤ 20 * M * Real.exp (1 / 20 * t / M) := by
      have h2 := Real.add_one_le_exp (1 / 20 * t / M)
      have h3 : 20 * M * (1 / 20 * t / M + 1) = t + 20 * M := by field_simp
      nlinarith
    simp only [Bg.weight, pow_zero, div_one]
    calc (1 + t) * Real.exp (-(1 / 10 * t / M))
        ≤ 20 * M * Real.exp (1 / 20 * t / M) * Real.exp (-(1 / 10 * t / M)) := by gcongr
      _ = 20 * M * Real.exp (-(1 / 20 * t / M)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end PlanarDrift.FlowBonds
