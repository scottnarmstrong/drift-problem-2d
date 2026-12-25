module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PlanarDrift.Proofs.Flow.Series.Weights

/-! Weights on `ℤ²` for `Statements/Flow/Diffusivity.lean` (§7.5, §7.6): a change of
the argument by at most `4ℓ`, the number of points in a square, and sums over several points. -/

public section

open Set Real
open PlanarDrift.FlowSeries (latticePoint_add)

namespace PlanarDrift.FlowDiff

theorem abs_int_le' (x : Fin 2 → ℤ) (i : Fin 2) : |(x i : ℝ)| ≤ ‖latticePoint x‖ := by
  simpa [latticePoint] using PiLp.norm_apply_le (latticePoint x) i

theorem norm_lattice_le (x : Fin 2 → ℤ) : ‖latticePoint x‖ ≤ 2 * ‖x‖ := by
  have h (i : Fin 2) : |(x i : ℝ)| ≤ ‖x‖ := by
    have := norm_le_pi_norm x i
    rwa [Int.norm_eq_abs] at this
  rw [EuclideanSpace.norm_eq]
  refine (sqrt_le_sqrt (y := (2 * ‖x‖) ^ 2) ?_).trans_eq (sqrt_sq (by positivity))
  rw [Fin.sum_univ_two]
  simp only [latticePoint, Real.norm_eq_abs]
  nlinarith [h 0, h 1, abs_nonneg (x 0 : ℝ), abs_nonneg (x 1 : ℝ), norm_nonneg x]

theorem weight_nonneg' (a : ℕ) (κ M : ℝ) (x : Fin 2 → ℤ) : 0 ≤ Bg.weight a κ M x := by
  unfold Bg.weight; positivity

/-- `(1+|x|) ϖ(x)² ≤ ϖ(x)`, and similar relations. -/
theorem mul_weight_add (a b : ℕ) (κ M : ℝ) (hκ : 0 ≤ κ) (hM : 0 < M) (x : Fin 2 → ℤ) :
    Bg.weight a κ M x * Bg.weight b κ M x ≤ Bg.weight (a + b) κ M x := by
  have h2 : exp (-(κ * ‖latticePoint x‖ / M)) ≤ 1 := by
    refine exp_le_one_iff.2 ?_
    have : 0 ≤ κ * ‖latticePoint x‖ / M := by positivity
    linarith
  unfold Bg.weight
  rw [div_mul_div_comm, ← pow_add]
  gcongr
  exact mul_le_of_le_one_left (exp_pos _).le h2

/-- A bond changes its weight by a factor `Cℓ` if its end points move by at most `4ℓ`. -/
theorem weight_shift_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {M : ℝ} (hM : (ℓ : ℝ) ≤ M) {x y : Fin 2 → ℤ}
    (h : ‖y - x‖ ≤ 4 * ℓ) :
    Bg.weight 1 (1 / 10) M y ≤ 27 * ℓ * Bg.weight 1 (1 / 10) M x := by
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hM0 : 0 < M := by linarith
  have h1 := (norm_lattice_le (y - x)).trans (mul_le_mul_of_nonneg_left h zero_le_two)
  have h2 : latticePoint y = latticePoint x + latticePoint (y - x) := by
    rw [← latticePoint_add, add_sub_cancel]
  have h3 : ‖latticePoint x‖ ≤ ‖latticePoint y‖ + 8 * ℓ := by
    have := norm_sub_le (latticePoint y) (latticePoint (y - x))
    rw [h2, add_sub_cancel_right, ← h2] at this
    linarith
  have h4 : exp (-(1 / 10 * ‖latticePoint y‖ / M)) ≤
      3 * exp (-(1 / 10 * ‖latticePoint x‖ / M)) := by
    have h5 : exp (-(1 / 10 * ‖latticePoint y‖ / M)) ≤
        exp (1 + -(1 / 10 * ‖latticePoint x‖ / M)) := by
      refine exp_le_exp.2 ?_
      rw [← sub_eq_add_neg, neg_le_sub_iff_le_add, ← sub_le_iff_le_add, ← sub_div, div_le_one hM0]
      linarith
    rw [exp_add] at h5
    refine h5.trans ?_
    gcongr
    linarith [exp_one_lt_d9]
  unfold Bg.weight
  rw [pow_one, pow_one, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h6 : 1 + ‖latticePoint x‖ ≤ 9 * ℓ * (1 + ‖latticePoint y‖) := by
    nlinarith [norm_nonneg (latticePoint y)]
  calc _ ≤ 3 * exp (-(1 / 10 * ‖latticePoint x‖ / M)) * (9 * ℓ * (1 + ‖latticePoint y‖)) := by
        gcongr
    _ = _ := by ring

/-- The indicator function of the square `|x|_∞ ≤ n`. -/
@[expose] noncomputable def near (n : ℕ) (x : Fin 2 → ℤ) : ℝ := if ‖x‖ ≤ n then 1 else 0

theorem near_nonneg (n : ℕ) (x : Fin 2 → ℤ) : 0 ≤ near n x := by
  unfold near; split_ifs <;> norm_num

theorem near_eq_one {n : ℕ} {x : Fin 2 → ℤ} (h : ‖x‖ ≤ n) : near n x = 1 := ite_eq_left h

/-- There are at most `C n²` points in the square `|x|_∞ ≤ n`. -/
theorem exists_sum_near : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    Summable (near n) ∧ ∑' x, near n x ≤ C * n ^ 2 := by
  obtain ⟨C, hC⟩ := Bg.LatticeSum.proof 1 one_pos
  refine ⟨12 * |C|, by positivity, fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := hC (2 * n) 0 (by linarith)
  have h3 (x : Fin 2 → ℤ) : near n x ≤ 3 * Bg.weight 0 1 (2 * n) x := by
    unfold near
    split_ifs with h
    · have h4 := (norm_lattice_le x).trans (mul_le_mul_of_nonneg_left h zero_le_two)
      have h5 : exp (-1) ≤ exp (-(1 * ‖latticePoint x‖ / (2 * n))) := by
        refine exp_le_exp.2 (neg_le_neg ?_)
        rw [div_le_one (by positivity)]
        linarith
      have h6 : (1 : ℝ) / 3 ≤ exp (-1) := by
        rw [exp_neg, one_div]
        exact inv_anti₀ (exp_pos _) (by linarith [exp_one_lt_d9])
      rw [Bg.weight, pow_zero, div_one]
      linarith
    · exact mul_nonneg (by norm_num) (weight_nonneg' _ _ _ _)
  have h7 : Summable (near n) := (h1.mul_left 3).of_nonneg_of_le (near_nonneg n) h3
  refine ⟨h7, (h7.tsum_le_tsum h3 (h1.mul_left 3)).trans ?_⟩
  rw [tsum_mul_left]
  have h8 : C * (2 * n) ^ 2 ≤ |C| * (2 * n) ^ 2 := by gcongr; exact le_abs_self C
  have h9 : Bg.weightSum (2 * n) 0 = (2 * n : ℝ) ^ 2 := rfl
  rw [h9] at h2
  nlinarith

/-- The first point of `m + 1` points and the others. -/
@[expose] def consE (ι : Type*) (m : ℕ) : ι × (Fin m → ι) ≃ (Fin (m + 1) → ι) where
  toFun q := Fin.cons q.1 q.2
  invFun p := (p 0, fun j => p j.succ)
  left_inv q := by simp
  right_inv p := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp

theorem consE_apply {ι : Type*} {m : ℕ} (q : ι × (Fin m → ι)) :
    consE ι m q = (Fin.cons q.1 q.2 : Fin (m + 1) → ι) := rfl

/-- A sum over several points of a product of functions of one point. -/
theorem hasSum_prod_fin {ι : Type*} {m : ℕ} {f : Fin m → ι → ℝ} {S : Fin m → ℝ}
    (h0 : ∀ j x, 0 ≤ f j x) (h : ∀ j, HasSum (f j) (S j)) :
    HasSum (fun p : Fin m → ι => ∏ j, f j (p j)) (∏ j, S j) := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique fun p : Fin 0 → ι => (1 : ℝ)
  | succ m ih =>
    have h1 := ih (fun j => h0 j.succ) fun j => h j.succ
    set F : (Fin m → ι) → ℝ := fun p => ∏ j, f (Fin.succ j) (p j) with hF
    have h4 : 0 ≤ F := fun p => Finset.prod_nonneg fun j _ => h0 j.succ (p j)
    have h6 : 0 ≤ f 0 := h0 0
    have h5 := Summable.mul_of_nonneg (h 0).summable h1.summable h6 h4
    have h2 := HasSum.mul (h 0) h1 h5
    rw [Fin.prod_univ_succ, ← (consE ι m).hasSum_iff]
    have h3 : (fun p : Fin (m + 1) → ι => ∏ j, f j (p j)) ∘ consE ι m =
        fun q => f 0 q.1 * ∏ j : Fin m, f j.succ (q.2 j) := by
      funext q
      simp [Fin.prod_univ_succ, consE_apply]
    rw [h3]
    exact h2

end PlanarDrift.FlowDiff
