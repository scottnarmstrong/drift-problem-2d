module

public import PlanarDrift.Statements.Sharp.Test
public import PlanarDrift.Statements.Sharp.Iterated

/-! `Sharp.Test.Numbers.Stmt` (§§13–13.1 of the paper), from `Sharp.Numbers`: the parameters of
Section 13 for large powers of two. -/

public section

open MeasureTheory Filter Set

namespace PlanarDrift.TestNumbers

/-- `Residual.IsRegular` for a small `ε'`, together with `2N ≤ g^{-ε}` and
`δ ≤ g^{1/2-ε}`, gives all clauses of `Sharp.IsLarge`. -/
private lemma isLarge {S : Scales} {C ε ε' : ℝ} (reg : Residual.IsRegular S C ε')
    (hε' : 0 < ε') (hle : ε' ≤ ε) (h1000 : ε' ≤ 1 / 1000) (hA : 100 ≤ S.A) (hCst : 1 ≤ S.Cst)
    (hP : 1 ≤ S.P) (hr : 1 ≤ S.r) (hN : 2 * (S.N : ℝ) ≤ S.g ^ (-ε))
    (hδ : S.δ ≤ S.g ^ (1 / 2 - ε)) : Sharp.IsLarge S ε := by
  have hg := reg.g_pos
  have hg' : S.g ≤ 1 / 1000 := reg.g_le.trans h1000
  have hg1 : S.g ≤ 1 := hg'.trans (by norm_num)
  have hinv : 1 ≤ ε'⁻¹ := (one_le_inv₀ hε').2 (h1000.trans (by norm_num))
  have hlog : 1 ≤ Real.log S.g⁻¹ := hinv.trans reg.le_log
  have hr₀ : 1 ≤ S.r₀ := hinv.trans reg.le_r₀
  have hr0 : 0 < S.r := zero_lt_one.trans_le hr
  have hN1 : 1 ≤ S.N := reg.odd_N.pos
  have hN1' : (1 : ℝ) ≤ S.N := by exact_mod_cast hN1
  have h24 : 24 ≤ S.N := by
    have h : (100 : ℝ) * 1 * 1 ≤ S.A * S.P * Real.log S.g⁻¹ := by
      gcongr
    have h' : (100 : ℝ) ≤ S.N := by linarith [reg.le_N]
    have : 100 ≤ S.N := by exact_mod_cast h'
    omega
  have hsq : √S.g ≤ S.D := by
    refine Real.sqrt_le_sqrt ?_
    exact le_mul_of_one_le_right hg.le hlog
  have hD : S.D ≤ S.δ := by
    have h1 : S.D ≤ √(S.P * S.g) * Real.log S.g⁻¹ := by
      rw [Scales.D, Real.sqrt_le_left (by positivity), mul_pow,
        Real.sq_sqrt (by positivity)]
      have a : S.g ≤ S.P * S.g := le_mul_of_one_le_left hg.le hP
      have b : Real.log S.g⁻¹ ≤ Real.log S.g⁻¹ ^ 2 := le_self_pow₀ hlog two_ne_zero
      exact mul_le_mul a b (by positivity) (by positivity)
    have h2 : (1 : ℝ) ≤ S.A * S.Cst * S.N ^ 2 := by
      have : (1 : ℝ) * 1 * 1 ≤ S.A * S.Cst * S.N ^ 2 := by
        gcongr
        · exact le_trans (by norm_num) hA
        · exact one_le_pow₀ hN1'
      simpa using this
    calc S.D ≤ 1 * (√(S.P * S.g) * Real.log S.g⁻¹) := by rwa [one_mul]
      _ ≤ (S.A * S.Cst * S.N ^ 2) * (√(S.P * S.g) * Real.log S.g⁻¹) := by
        gcongr
      _ = S.δ := by rw [Scales.δ]; ring
  have hsmall : S.g ^ (S.P / 4) ≤ S.g ^ (1 / 10 : ℝ) / 2 := by
    have a : S.g ^ (S.P / 4) ≤ S.g ^ (1 / 10 + 3 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)
    have b : S.g ^ (3 / 20 : ℝ) ≤ 1 / 2 := by
      have c : S.g ^ (3 / 20 : ℝ) ≤ ((1 / 2 : ℝ) ^ (20 / 3 : ℝ)) ^ (3 / 20 : ℝ) := by
        refine Real.rpow_le_rpow hg.le (hg'.trans ?_) (by norm_num)
        have d : (1 / 2 : ℝ) ^ (7 : ℝ) ≤ (1 / 2 : ℝ) ^ (20 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        refine le_trans ?_ d
        rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      rwa [← Real.rpow_mul (by norm_num), show (20 / 3 : ℝ) * (3 / 20) = 1 by norm_num,
        Real.rpow_one] at c
    refine a.trans ?_
    rw [Real.rpow_add hg, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (b.trans_eq (one_div 2)) (by positivity)
  have hlo : max 1 (S.g ^ (S.P / 4) * S.r) ≤ S.r₀ := by
    refine max_le hr₀ ?_
    have := hsmall.trans reg.le_h
    rwa [Scales.h, le_div_iff₀ hr0] at this
  have hhi : S.r₀ ≤ S.g ^ (1 / 40 : ℝ) * S.r := by
    have a : S.g ^ (1 / 10 : ℝ) ≤ S.g ^ (1 / 40 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
    have := reg.h_le.trans a
    rwa [Scales.h, div_le_iff₀ hr0] at this
  obtain ⟨-, hc1, hc2, -⟩ := reg.lengths S.r₀ hlo hhi
  exact
    { g_pos := hg
      g_le := reg.g_le.trans hle
      one_le_r := hr
      le_r₀ := (inv_anti₀ hε' hle).trans reg.le_r₀
      one_le_r₀ := hr₀
      le_h := reg.le_h
      h_le := reg.h_le
      odd_N := reg.odd_N
      le_N := h24
      N_le := by linarith
      sqrt_le := hsq
      D_le := hD
      δ_le := hδ
      le_coupling := hc1
      coupling_le := hc2
      σ_mem := reg.σ_mem }

end PlanarDrift.TestNumbers

namespace PlanarDrift

/-- `Sharp.Test.Numbers` (§§13–13.1), from `Sharp.Numbers`. -/
theorem Sharp.Test.Numbers.proof_of (hNum : Sharp.Numbers.Stmt) : Sharp.Test.Numbers.Stmt := by
  intro μ hμ Q hQ A hA
  obtain ⟨C, -, H⟩ := hNum μ Q hQ
  obtain ⟨P₀, H1⟩ := H A hA
  refine ⟨max P₀ 1, fun Cst P hCst hP => ?_⟩
  obtain ⟨η₀, hη₀, H2⟩ := H1 Cst P hCst ((le_max_left _ _).trans hP)
  refine ⟨η₀, hη₀, fun η hη hind ε hε => ?_⟩
  have hε' : 0 < min ε (1 / 1000) := lt_min hε (by norm_num)
  have h2 := H2 η hη hind (min ε (1 / 1000)) 2 ε hε' hε
  have h1 := H2 η hη hind (min ε (1 / 1000)) 1 ε hε' hε
  filter_upwards [h2, h1] with n a b
  refine TestNumbers.isLarge a.1 hε' (min_le_left _ _) (min_le_right _ _) hA hCst
    ((le_max_right _ _).trans hP) (one_le_pow₀ one_le_two) a.2.2.1 ?_
  have := b.2.2.2
  rwa [one_mul] at this

end PlanarDrift
