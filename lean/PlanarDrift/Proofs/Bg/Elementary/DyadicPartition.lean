module

public import PlanarDrift.Statements.Bg.Elementary
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Proof of `Bg.DyadicPartition.Stmt` (node `b.partition`, §10.4 of the paper): the radial
partition of `ℝ² \ {0}` is the difference `φ(x) - φ(2x)` of a radial cutoff `φ`, whose dilates
telescope. -/

public section

open Set
open scoped BigOperators

namespace PlanarDrift

namespace Elementary

/-- The radial cutoff: one for `‖x‖² ≤ 3/2`, zero for `‖x‖² ≥ 3`. -/
private noncomputable def radialStep (x : Plane) : ℝ :=
  Real.smoothTransition (2 - 2 / 3 * ‖x‖ ^ 2)

private theorem radialStep_smooth : ContDiff ℝ (⊤ : ℕ∞) radialStep :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

private theorem radialStep_one {x : Plane} (hx : ‖x‖ ^ 2 ≤ 3 / 2) : radialStep x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem radialStep_zero {x : Plane} (hx : 3 ≤ ‖x‖ ^ 2) : radialStep x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private noncomputable def dyadicFactor (x : Plane) : ℝ :=
  radialStep x - radialStep ((2 : ℝ) • x)

private theorem norm_two_smul_sq (x : Plane) : ‖(2 : ℝ) • x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_two]
  norm_num

private theorem dyadicFactor_tsupport :
    tsupport dyadicFactor ⊆ {x : Plane | 3 / 8 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 3} := by
  refine closure_minimal (fun x hx => ?_) ?_
  · constructor
    · by_contra h
      have h1 : radialStep x = 1 := radialStep_one (by linarith)
      have h2 : radialStep ((2 : ℝ) • x) = 1 :=
        radialStep_one (by rw [norm_two_smul_sq]; linarith)
      exact hx (by rw [dyadicFactor, h1, h2, sub_self])
    · by_contra h
      have h1 : radialStep x = 0 := radialStep_zero (by linarith)
      have h2 : radialStep ((2 : ℝ) • x) = 0 :=
        radialStep_zero (by rw [norm_two_smul_sq]; nlinarith only [h])
      exact hx (by rw [dyadicFactor, h1, h2, sub_self])
  · exact (isClosed_le continuous_const (continuous_norm.pow 2)).inter
      (isClosed_le (continuous_norm.pow 2) continuous_const)

private theorem dyadicFactor_isTest :
    IsTest {x : Plane | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2} dyadicFactor := by
  refine ⟨?_, ?_, ?_⟩
  · exact radialStep_smooth.sub (radialStep_smooth.comp (contDiff_const_smul (2 : ℝ)))
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) 2) fun x hx => ?_
    refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
    have h2 := (dyadicFactor_tsupport h).2
    rw [mem_closedBall_zero_iff]
    nlinarith only [h2, norm_nonneg x]
  · intro x hx
    obtain ⟨h1, h2⟩ := dyadicFactor_tsupport hx
    constructor
    · nlinarith only [h1, norm_nonneg x]
    · nlinarith only [h2, norm_nonneg x]

private theorem dyadicFactor_nonneg (x : Plane) : 0 ≤ dyadicFactor x := by
  refine sub_nonneg.2 (Real.smoothTransition.monotone ?_)
  rw [norm_two_smul_sq]
  nlinarith only [sq_nonneg ‖x‖]

private theorem dyadicFactor_radial {x y : Plane} (h : ‖x‖ = ‖y‖) :
    dyadicFactor x = dyadicFactor y := by
  simp only [dyadicFactor, radialStep, norm_two_smul_sq, h]

private theorem dyadicFactor_sum {x : Plane} (hx : x ≠ 0) :
    ∑ᶠ j : ℤ, dyadicFactor ((2 : ℝ) ^ (-j) • x) = 1 := by
  set f : ℤ → ℝ := fun j => radialStep ((2 : ℝ) ^ (-j) • x) with hf
  set g : ℤ → ℝ := fun j => -f (j - 1) with hg
  have he (j : ℤ) : dyadicFactor ((2 : ℝ) ^ (-j) • x) = g j - g (j + 1) := by
    have h2 : (2 : ℝ) • (2 : ℝ) ^ (-j) • x = (2 : ℝ) ^ (-(j - 1)) • x := by
      rw [smul_smul, neg_sub, sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_one]
    simp only [dyadicFactor, h2, hg, hf, add_sub_cancel_right]
    ring
  have hnorm (j : ℤ) : ‖(2 : ℝ) ^ (-j) • x‖ = (2 : ℝ) ^ (-j) * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _)]
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (‖x‖ + 2 / ‖x‖) (one_lt_two (α := ℝ))
  have hM1 : ‖x‖ < 2 ^ M := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hM
  have hM2 : 2 / ‖x‖ < 2 ^ M := lt_of_le_of_lt (le_add_of_nonneg_left hr.le) hM
  rw [div_lt_iff₀ hr] at hM2
  set N : ℕ := M + 1 with hN
  have hone (j : ℤ) (hj : (M : ℤ) ≤ j) : f j = 1 := by
    refine radialStep_one ?_
    have h1 : (2 : ℝ) ^ (-j) ≤ (2 : ℝ) ^ (-(M : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    have h2 : (2 : ℝ) ^ (-j) * ‖x‖ ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right h1 hr.le).trans ?_
      rw [zpow_neg, zpow_natCast, inv_mul_le_iff₀ (by positivity), mul_one]
      exact hM1.le
    rw [hnorm]
    have h3 : 0 ≤ (2 : ℝ) ^ (-j) * ‖x‖ := mul_nonneg (zpow_nonneg zero_le_two _) hr.le
    nlinarith only [h2, h3]
  have hzero (j : ℤ) (hj : j ≤ -(M : ℤ)) : f j = 0 := by
    refine radialStep_zero ?_
    have h1 : (2 : ℝ) ^ (M : ℤ) ≤ (2 : ℝ) ^ (-j) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    have h2 : 2 ≤ (2 : ℝ) ^ (-j) * ‖x‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hr.le)
      rw [zpow_natCast]
      exact hM2.le
    rw [hnorm]
    nlinarith only [h2]
  have hsub : Function.support (fun j : ℤ => dyadicFactor ((2 : ℝ) ^ (-j) • x)) ⊆
      Finset.Ico (-(N : ℤ)) N := by
    intro j hj
    rw [Function.mem_support, he] at hj
    simp only [hg, add_sub_cancel_right, neg_sub_neg] at hj
    rw [Finset.coe_Ico, Set.mem_Ico]
    constructor
    · by_contra h
      exact hj (by rw [hzero j (by omega), hzero (j - 1) (by omega), sub_self])
    · by_contra h
      exact hj (by rw [hone j (by omega), hone (j - 1) (by omega), sub_self])
  rw [finsum_eq_sum_of_support_subset _ hsub]
  simp_rw [he]
  rw [Finset.sum_Ico_int_sub]
  simp only [hg]
  rw [neg_sub_neg, hone ((N : ℤ) - 1) (by omega), hzero (-(N : ℤ) - 1) (by omega), sub_zero]

end Elementary

theorem Bg.DyadicPartition.proof : Bg.DyadicPartition.Stmt :=
  ⟨Elementary.dyadicFactor, Elementary.dyadicFactor_isTest, Elementary.dyadicFactor_nonneg,
    fun _ _ h => Elementary.dyadicFactor_radial h, fun _ h => Elementary.dyadicFactor_sum h⟩

end PlanarDrift
