module

public import PlanarDrift.Statements.Model.Killed
import PlanarDrift.Proofs.Bg.Spaces.Test
import PlanarDrift.Proofs.Model.KilledB.Basic
import PlanarDrift.Proofs.Model.KilledB.Calc
import PlanarDrift.Proofs.Model.KilledB.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Target `Killed.Decay` (`u.model.killed.local`, second part, (5.9), §5.2): the
probability of leaving `U` before the time `T_r` is at most `C e^{-cd/r}` at a point `x` with
`B_d(x) ⊆ U`.

With `s(y) = ε (cosh(k(y₁-x₁)) + cosh(k(y₂-x₂)))`, `k = c/r`, `ε = 2/cosh(kd/2)`, the function
`φ = q(s)` is a test function in `B_d(x)`, where `q(s) = 1-s` for small `s`, `q ≤ 1-s` in `[0,1]`
and `q = 0` for `s ≥ 1`. For small `c` one has `(1+r²𝓛)φ ≤ 1`, so `P_r^U 1(x) ≥ φ(x) = q(2ε)`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

namespace KilledB

/-- The profile: `1-s` for `s ≤ 1/2`, at most `1-s` in `[0,1]`, and zero for `s ≥ 1`. -/
private theorem exists_profile : ∃ (q : ℝ → ℝ) (M : ℝ), ContDiff ℝ (⊤ : ℕ∞) q ∧ 0 ≤ M ∧
    (∀ s ≤ 1 / 2, q s = 1 - s) ∧ (∀ s ≤ 1, q s ≤ 1 - s) ∧ (∀ s, 1 ≤ s → q s = 0) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, |deriv q s| ≤ M ∧ |deriv (deriv q) s| ≤ M := by
  set q : ℝ → ℝ := fun s => (1 - s) * Real.smoothTransition (2 - 2 * s) with hq
  have h : ContDiff ℝ (⊤ : ℕ∞) q := (contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have h1 := differentiable_deriv h
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    h1.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (differentiable_deriv h1).continuous.continuousOn
  refine ⟨q, max 0 (max M1 M2), h, le_max_left _ _, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ⟨(hM1 s hs).trans ?_, (hM2 s hs).trans ?_⟩⟩
  · rw [hq]
    dsimp only
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  · exact mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one _)
  · rw [hq]
    dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- `(1+r²𝓛)φ ≤ 1` for `φ = q(ε coshSum)`, in terms of `θ = r⁻²`. -/
private theorem supersolution {q : ℝ → ℝ} {M A c η r ε : ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hM : 0 ≤ M) (hq1 : ∀ s ≤ 1, q s ≤ 1 - s) (hq0 : ∀ s, 1 ≤ s → q s = 0)
    (hqM : ∀ s ∈ Icc (0 : ℝ) 1, |deriv q s| ≤ M ∧ |deriv (deriv q) s| ≤ M) (hc : 0 < c)
    (hc1 : c ≤ 1) (hcM : c * (M * (2 + A)) ≤ 1) (hr : 0 < r) (hη : |η| * r ≤ A)
    (hε : 0 < ε) {b : Plane → Plane} (hb1 : ∀ x, ‖b x‖ ≤ 1) (x y : Plane) :
    (r ^ 2)⁻¹ * q (ε * coshSum (c / r) x y) -
      generator η b (fun y => q (ε * coshSum (c / r) x y)) y ≤ (r ^ 2)⁻¹ := by
  have hS := contDiff_coshSum (c / r) x
  have hG : ContDiff ℝ (⊤ : ℕ∞) fun t => q (ε * t) := hq.comp (contDiff_const.mul contDiff_id)
  set s := ε * coshSum (c / r) x y with hs
  have hs0 : 0 < s := mul_pos hε (coshSum_pos _ _ _)
  have hr2 : 0 < (r ^ 2)⁻¹ := by positivity
  rcases lt_or_ge 1 s with h | h
  · have h0 : (fun y => q (ε * coshSum (c / r) x y)) =ᶠ[𝓝 y] fun _ => 0 := by
      have hcont : Continuous fun y => ε * coshSum (c / r) x y :=
        continuous_const.mul hS.continuous
      filter_upwards [hcont.continuousAt.eventually_const_lt h] with w hw
      exact hq0 _ hw.le
    rw [generator, h0.gradient_eq, (InnerProductSpace.laplacian_congr_nhds h0).self_of_nhds,
      hq0 s h.le, gradient, fderiv_fun_const]
    simp only [mul_zero, Pi.zero_apply, map_zero, inner_zero_right, sub_zero]
    rw [show Δ (fun _ : Plane => (0 : ℝ)) y = 0 by
      rw [laplacian_eq_sum_test contDiff_const]; simp]
    linarith
  · have d1 : ∀ t, deriv (fun t => q (ε * t)) t = ε * deriv q (ε * t) := fun t => by
      rw [deriv_comp_mul_left ε q t, smul_eq_mul]
    have d2 : ∀ t, deriv (deriv fun t => q (ε * t)) t = ε ^ 2 * deriv (deriv q) (ε * t) :=
      fun t => by
        rw [funext d1, deriv_const_mul_field, deriv_comp_mul_left ε (deriv q) t, smul_eq_mul]
        ring
    obtain ⟨m1, m2⟩ := hqM s ⟨hs0.le, h⟩
    have hk : 0 < c / r := by positivity
    have hg := norm_gradient_coshSum_le hk.le x y
    have hp := coshSum_pos (c / r) x y
    rw [generator, laplacian_comp hG hS, gradient_comp hG hS, d1, d2, laplacian_coshSum, ← hs]
    set D := ∇ (coshSum (c / r) x) y with hD
    set T := coshSum (c / r) x y with hT
    have t1 : |ε ^ 2 * deriv (deriv q) s * ‖D‖ ^ 2| ≤ M * ((c / r) ^ 2 * s) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_nonneg (sq_nonneg ‖D‖)]
      calc _ ≤ ε ^ 2 * M * (c / r * T) ^ 2 := by gcongr
        _ = M * ((c / r) ^ 2 * (s * s)) := by rw [hs]; ring
        _ ≤ M * ((c / r) ^ 2 * (s * 1)) := by gcongr
        _ = _ := by rw [mul_one]
    have t2 : |ε * deriv q s * ((c / r) ^ 2 * T)| ≤ M * ((c / r) ^ 2 * s) := by
      rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos (by positivity : 0 < (c / r) ^ 2 * T)]
      calc _ ≤ ε * M * ((c / r) ^ 2 * T) := by gcongr
        _ = _ := by rw [hs]; ring
    have t3 : |η * ⟪b y, (ε * deriv q s) • D⟫| ≤ |η| * (M * (c / r * s)) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg η)
      refine (mul_le_of_le_one_left (norm_nonneg _) (hb1 y)).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
      calc _ ≤ ε * M * (c / r * T) := by gcongr
        _ = _ := by rw [hs]; ring
    have t4 : |η| * (M * (c / r * s)) ≤ (r ^ 2)⁻¹ * (A * (M * (c * s))) := by
      have e : |η| * (M * (c / r * s)) = (r ^ 2)⁻¹ * (|η| * r * (M * (c * s))) := by
        field_simp
      rw [e]
      gcongr
    have t5 : M * ((c / r) ^ 2 * s) ≤ (r ^ 2)⁻¹ * (M * (c * s)) := by
      have e : M * ((c / r) ^ 2 * s) = (r ^ 2)⁻¹ * (M * (c * c * s)) := by
        field_simp
      rw [e]
      gcongr
      exact mul_le_of_le_one_left hc.le hc1
    have t6 : (r ^ 2)⁻¹ * q s ≤ (r ^ 2)⁻¹ * (1 - s) :=
      mul_le_mul_of_nonneg_left (hq1 s h) hr2.le
    have t7 : (r ^ 2)⁻¹ * (s * (c * (M * (2 + A)))) ≤ (r ^ 2)⁻¹ * (s * 1) := by gcongr
    have a1 := (abs_le.1 t1).1
    have a2 := (abs_le.1 t2).1
    have a3 := (abs_le.1 t3).2
    nlinarith

private theorem half_le_abs {x y : Plane} {d : ℝ} (hd : 0 < d) (h : d ≤ dist y x) :
    d / 2 ≤ |y 0 - x 0| ∨ d / 2 ≤ |y 1 - x 1| := by
  by_contra hn
  rw [not_or, not_le, not_le] at hn
  have h1 : dist y x ^ 2 = |y 0 - x 0| ^ 2 + |y 1 - x 1| ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  have h2 := pow_le_pow_left₀ hd.le h 2
  have h3 := pow_lt_pow_left₀ hn.1 (abs_nonneg _) two_ne_zero
  have h4 := pow_lt_pow_left₀ hn.2 (abs_nonneg _) two_ne_zero
  nlinarith

private theorem isTest_profile {q : ℝ → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hq0 : ∀ s, 1 ≤ s → q s = 0) {k d : ℝ} (hk : 0 < k) (hd : 0 < d) (x : Plane) :
    IsTest (Metric.ball x d) fun y => q (2 / Real.cosh (k * d / 2) * coshSum k x y) := by
  set ε := 2 / Real.cosh (k * d / 2) with hε
  have hc : Continuous fun y => ε * coshSum k x y :=
    continuous_const.mul (contDiff_coshSum k x).continuous
  have h1 : tsupport (fun y => q (ε * coshSum k x y)) ⊆ {y | ε * coshSum k x y ≤ 1} := by
    refine closure_minimal (fun y hy => ?_) (isClosed_le hc continuous_const)
    by_contra h
    exact hy (hq0 _ (not_le.1 h).le)
  have h2 : {y | ε * coshSum k x y ≤ 1} ⊆ Metric.ball x d := fun y hy => by
    rw [Metric.mem_ball]
    by_contra h
    have hp := Real.cosh_pos (k * d / 2)
    have key : ∀ t : ℝ, d / 2 ≤ |t| → Real.cosh (k * d / 2) ≤ Real.cosh (k * t) := fun t ht => by
      rw [Real.cosh_le_cosh, abs_mul, abs_of_pos hk, abs_of_pos (by positivity)]
      calc _ = k * (d / 2) := by ring
        _ ≤ _ := by gcongr
    have h3 : Real.cosh (k * d / 2) ≤ coshSum k x y := by
      rcases half_le_abs hd (not_lt.1 h) with h' | h'
      · exact (key _ h').trans (cosh_le_coshSum k x y).1
      · exact (key _ h').trans (cosh_le_coshSum k x y).2
    have h4 : (2 : ℝ) ≤ ε * coshSum k x y := by
      calc (2 : ℝ) = ε * Real.cosh (k * d / 2) := by rw [hε]; field_simp
        _ ≤ _ := by gcongr
    have h5 : ε * coshSum k x y ≤ 1 := hy
    linarith
  refine ⟨hq.comp (contDiff_const.mul (contDiff_coshSum k x)), ?_, h1.trans h2⟩
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
    (Metric.isBounded_ball.subset (h1.trans h2))

end KilledB

open KilledB

theorem Killed.Decay.proof_of (hK : Killed.Solves.Stmt) (hL : Resolvent.Law.Stmt) :
    Killed.Decay.Stmt := by
  intro A
  obtain ⟨q, M, hq, hM, hq2, hq1, hq0, hqM⟩ := exists_profile
  set c : ℝ := min 1 (M * (2 + |A|) + 1)⁻¹ with hc
  have hp : 0 < M * (2 + |A|) + 1 := by positivity
  have hc0 : 0 < c := lt_min one_pos (inv_pos.2 hp)
  have hcM : c * (M * (2 + |A|)) ≤ 1 := by
    calc c * (M * (2 + |A|)) ≤ (M * (2 + |A|) + 1)⁻¹ * (M * (2 + |A|) + 1) := by
          refine mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ hp.ne'
  refine ⟨16, c / 2, by positivity, fun η r b hr hA hb hb1 U x d hU hUb => ?_⟩
  rcases le_or_gt d 0 with hd | hd
  · refine (exitProb_le_one U η b r x).trans ?_
    have h1 : 0 ≤ -(c / 2 * d / r) := by
      rw [neg_nonneg]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd) hr.le
    linarith [Real.one_le_exp h1]
  set k : ℝ := c / r with hk
  have hk0 : 0 < k := by positivity
  set ε := 2 / Real.cosh (k * d / 2) with hε
  have hcp := Real.cosh_pos (k * d / 2)
  have hε0 : 0 < ε := by positivity
  have hφ := (isTest_profile hq hq0 hk0 hd x).mono hUb
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  have hfin := isFiniteMeasure_killedLaw (η := η) hL hr hb hb1 U x
  have h1 := killedSol_test (η := η) hK hU (Or.inl hθ) hb hb1 hφ x
  have hi := (hK U η _ b hU (Or.inl hθ) hb hb1 _ (memLp_dynkin η (r ^ 2)⁻¹ hb hb1 hφ _)).1 x
  have hi' : Integrable _ (killedLaw U η b r x) := hi.smul_measure ENNReal.ofReal_ne_top
  have h2 := integral_mono hi' (integrable_const (r ^ 2)⁻¹) fun y =>
    supersolution hq hM hq1 hq0 hqM hc0 (min_le_left _ _) hcM hr
      (hA.trans (le_abs_self A)) hε0 hb1 x y
  have h3 := killedMean_eq U η b r (fun y => (r ^ 2)⁻¹ * q (ε * coshSum k x y) -
    generator η b (fun y => q (ε * coshSum k x y)) y) x
  rw [h1, coshSum_self] at h3
  rw [integral_const, smul_eq_mul, mul_comm _ (r ^ 2)⁻¹] at h2
  have h4 : q (ε * 2) ≤ (killedLaw U η b r x).real univ := by
    refine le_of_mul_le_mul_left ?_ hθ
    rw [← h3]
    exact h2
  have h5 : exitProb U η b r x ≤ 4 * ε := by
    rcases le_or_gt (ε * 2) (1 / 2) with h | h
    · rw [hq2 _ h] at h4
      rw [exitProb]
      linarith
    · exact (exitProb_le_one U η b r x).trans (by linarith)
  refine h5.trans ?_
  have h6 : Real.exp (k * d / 2) / 2 ≤ Real.cosh (k * d / 2) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(k * d / 2))]
  have h7 : c / 2 * d / r = k * d / 2 := by rw [hk]; ring
  rw [h7, Real.exp_neg, hε]
  have h8 := Real.exp_pos (k * d / 2)
  calc 4 * (2 / Real.cosh (k * d / 2)) ≤ 4 * (2 / (Real.exp (k * d / 2) / 2)) := by gcongr
    _ = _ := by field_simp; norm_num

end PlanarDrift
