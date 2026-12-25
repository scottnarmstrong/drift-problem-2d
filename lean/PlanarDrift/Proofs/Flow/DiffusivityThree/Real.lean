module

public import PlanarDrift.Defs.FlowThree
public import PlanarDrift.Proofs.Flow.Diffusivity.Assembly

/-! Real inequalities for `Flow.DiffusivityThree.Stmt`, §7.6: the combination `three` of three
lengths, the factors `γ^n` with `γ = 1 - K⁻²`, and the tail of the series. -/

public section

open Set Real Filter Topology

namespace PlanarDrift.FlowDiffThree

open FlowDiff

/-- The weights `1`, `-1/2`, `1/16` of `three` have the sum `9/16`, and their absolute values have
a sum at most `2`. -/
theorem abs_three_diff_le (F : ℝ → ℝ) {K K' B μ : ℝ}
    (h : ∀ j : ℝ, j = 1 ∨ j = 2 ∨ j = 4 → |F (K' / j) - F (K / j) + μ| ≤ B) :
    |three F K' - three F K + 9 / 16 * μ| ≤ 2 * B := by
  have h1 := h 1 (Or.inl rfl)
  have h2 := h 2 (Or.inr (Or.inl rfl))
  have h4 := h 4 (Or.inr (Or.inr rfl))
  rw [div_one, div_one] at h1
  have hB : 0 ≤ B := (abs_nonneg _).trans h1
  simp only [three, smul_eq_mul]
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2]

/-- The change of `γ^n a` between two lengths, `γ = 1 - t`. -/
theorem abs_gamma_le {t t' a a' μ : ℝ} (n : ℕ) (ht' : 0 ≤ t') (htt : t' ≤ t) (ht : t ≤ 1) :
    |(1 - t') ^ n * a' - (1 - t) ^ n * a + μ| ≤
      |a' - a + μ| + n * t * |a' - a| + n * t * |a| := by
  have ht0 : 0 ≤ t := ht'.trans htt
  have key : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → |x - y| ≤ t →
      |x ^ n - y ^ n| ≤ n * t := by
    intro x y hx hy hxy
    refine (abs_pow_sub_pow_le x y n).trans ?_
    have hm : max |x| |y| ≤ 1 := by
      rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1]
      exact max_le hx.2 hy.2
    calc _ ≤ t * n * 1 := by
          gcongr
          exact pow_le_one₀ (le_max_of_le_left (abs_nonneg x)) hm
      _ = _ := by ring
  have m1 : (1 - t') ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m2 : (1 - t) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have k1 := key (1 - t') 1 m1 ⟨zero_le_one, le_rfl⟩
    (by rw [abs_le]; constructor <;> linarith)
  have k2 := key (1 - t') (1 - t) m1 m2 (by rw [abs_le]; constructor <;> linarith)
  rw [one_pow] at k1
  have e : (1 - t') ^ n * a' - (1 - t) ^ n * a + μ = (a' - a + μ) +
      ((1 - t') ^ n - 1) * (a' - a) + ((1 - t') ^ n - (1 - t) ^ n) * a := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr

/-- §7.6: the terms with at least forty corrections are at most `ε⁵`. -/
theorem eventually_tail_five (C : ℕ) : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), ∀ K : ℝ, 0 ≤ K →
    K ≤ 3 * g ^ (-(1 / 3) : ℝ) → 0 ≤ logs C g * g ^ (49 / 100 : ℝ) * K ∧
      logs C g * g ^ (49 / 100 : ℝ) * K ≤ 1 / 2 ∧
      (logs C g * g ^ (49 / 100 : ℝ) * K) ^ 40 ≤ (g ^ (49 / 100 : ℝ)) ^ 5 := by
  filter_upwards [eventually_const_logs_mul_rpow_le 3 C
    (show (1 / 8 : ℝ) < 49 / 100 - 1 / 3 by norm_num), eventually_pos,
    eventually_const_mul_rpow_le 1 (show (0 : ℝ) < 1 / 8 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num), eventually_le (show (0 : ℝ) < 1 by norm_num)]
    with g h1 hg h2 h3 K hK0 hK
  have hl := logs_nonneg (C := C) hg h3
  have hε := Real.rpow_nonneg hg.le (49 / 100 : ℝ)
  have h4 : logs C g * g ^ (49 / 100 : ℝ) * K ≤ g ^ (1 / 8 : ℝ) := by
    calc _ ≤ logs C g * g ^ (49 / 100 : ℝ) * (3 * g ^ (-(1 / 3) : ℝ)) := by gcongr
      _ = 3 * (logs C g * (g ^ (49 / 100 : ℝ) * g ^ (-(1 / 3) : ℝ))) := by ring
      _ ≤ _ := by rwa [← Real.rpow_add hg, ← sub_eq_add_neg]
  have h0 : 0 ≤ logs C g * g ^ (49 / 100 : ℝ) * K := by positivity
  refine ⟨h0, h4.trans (by linarith), ?_⟩
  calc _ ≤ (g ^ (1 / 8 : ℝ)) ^ 40 := by gcongr
    _ = g ^ (5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
      norm_num
    _ ≤ g ^ (49 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hg h3 (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast (g ^ (49 / 100 : ℝ)), ← Real.rpow_mul hg.le]
      norm_num

end PlanarDrift.FlowDiffThree
