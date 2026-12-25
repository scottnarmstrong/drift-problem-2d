module

public import PlanarDrift.Proofs.Bg.Harmonic.Polar
public import PlanarDrift.Proofs.Good.RatiosA.Density
public import PlanarDrift.Proofs.Bg.Spaces.Test

/-! For the target `Good.RingPotential` (`x.s8.psi`, §8.5): the function `φ₁ = ringPotential 1` is
`P(|y|²)` with a smooth function `P` of one variable. In the variable `u = |y|²` one has
`ψ₁ - ψ₂ = γ(u)`, `∫_{B_t} (ψ₁ - ψ₂) = π M(t²)` with `M' = γ`, and `P' = -Q/4`, `u Q(u) = M(u)`. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped Real

namespace PlanarDrift.RatiosA

/-- `ψ₁ - ψ₂` as a function of `u = |y|²`. -/
@[expose] noncomputable def gam (u : ℝ) : ℝ :=
  (∫ x, ringProfile x)⁻¹ * (expNegInvGlue (u - 1 / 3) * expNegInvGlue (2 / 3 - u)) -
    1 / 4 * ((∫ x, ringProfile x)⁻¹ *
      (expNegInvGlue (u / 4 - 1 / 3) * expNegInvGlue (2 / 3 - u / 4)))

theorem contDiff_gam : ContDiff ℝ (⊤ : ℕ∞) gam := by
  have h : ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞) fun u => expNegInvGlue (f u) := fun f hf => expNegInvGlue.contDiff.comp hf
  exact (contDiff_const.mul ((h _ (by fun_prop)).mul (h _ (by fun_prop)))).sub
    (contDiff_const.mul (contDiff_const.mul ((h _ (by fun_prop)).mul (h _ (by fun_prop)))))

theorem ringDensity_sub (y : Plane) : ringDensity 1 y - ringDensity 2 y = gam (‖y‖ ^ 2) := by
  have h1 : ‖(1 : ℝ)⁻¹ • y‖ ^ 2 = ‖y‖ ^ 2 := by simp
  have h2 : ‖(2 : ℝ)⁻¹ • y‖ ^ 2 = ‖y‖ ^ 2 / 4 := by
    rw [norm_smul, mul_pow, norm_inv, Real.norm_two]; ring
  rw [ringDensity, ringDensity, ringProfile, ringProfile, h1, h2, gam]
  ring

theorem gam_of_le {u : ℝ} (h : u ≤ 1 / 3) : gam u = 0 := by
  rw [gam, expNegInvGlue.zero_of_nonpos (x := u - 1 / 3) (by linarith),
    expNegInvGlue.zero_of_nonpos (x := u / 4 - 1 / 3) (by linarith)]
  simp

/-- The integral `M(u) = ∫₀ᵘ γ`. -/
@[expose] noncomputable def mas (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, gam v

theorem hasDerivAt_mas (u : ℝ) : HasDerivAt mas (gam u) u :=
  contDiff_gam.continuous.integral_hasStrictDerivAt 0 u |>.hasDerivAt

theorem contDiff_mas : ContDiff ℝ (⊤ : ℕ∞) mas := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u => (hasDerivAt_mas u).differentiableAt, ?_⟩
  rw [show deriv mas = gam from funext fun u => (hasDerivAt_mas u).deriv]
  exact contDiff_gam

theorem mas_of_le {u : ℝ} (h : u ≤ 1 / 3) : mas u = 0 := by
  rw [mas, intervalIntegral.integral_congr (g := fun _ => 0) fun v hv => ?_]
  · simp
  · rw [uIcc_eq_union] at hv
    exact gam_of_le (by rcases hv with hv | hv <;> linarith [hv.1, hv.2])

/-- `∫_{B_t} (ψ₁ - ψ₂) = π M(t²)`. -/
theorem integral_ball_sub {t : ℝ} (ht : 0 < t) :
    ∫ z in ball (0 : Plane) t, (ringDensity 1 z - ringDensity 2 z) = π * mas (t ^ 2) := by
  have hc : Continuous fun z => ringDensity 1 z - ringDensity 2 z :=
    (contDiff_ringDensity 1).continuous.sub (contDiff_ringDensity 2).continuous
  have hi : Integrable ((ball (0 : Plane) t).indicator
      fun z => ringDensity 1 z - ringDensity 2 z) := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) t)).mono_set
      ball_subset_closedBall
  rw [← integral_indicator measurableSet_ball, Harmonic.integral_polar hi 0]
  have e : ∀ r ∈ Ioi (0 : ℝ), r * ∫ θ in (-π)..π, (ball (0 : Plane) t).indicator
      (fun z => ringDensity 1 z - ringDensity 2 z) (0 + r • Harmonic.ang θ) =
      (Ioo 0 t).indicator (fun r => 2 * π * r * gam (r ^ 2)) r := by
    intro r hr
    have hn : ∀ θ, ‖(0 : Plane) + r • Harmonic.ang θ‖ = r := fun θ => by
      rw [zero_add, norm_smul, Harmonic.norm_ang, mul_one, Real.norm_of_nonneg (mem_Ioi.1 hr).le]
    have e1 : ∀ θ, (ball (0 : Plane) t).indicator (fun z => ringDensity 1 z - ringDensity 2 z)
        (0 + r • Harmonic.ang θ) = (Ioo 0 t).indicator (fun r => gam (r ^ 2)) r := by
      intro θ
      by_cases h : r < t
      · rw [indicator_of_mem (by rwa [mem_ball_zero_iff, hn]),
          indicator_of_mem (show r ∈ Ioo 0 t from ⟨hr, h⟩),
          ringDensity_sub, hn]
      · rw [indicator_of_notMem (by rwa [mem_ball_zero_iff, hn]),
          indicator_of_notMem fun h' => h h'.2]
    simp only [e1, intervalIntegral.integral_const, smul_eq_mul]
    by_cases h : r ∈ Ioo 0 t
    · rw [indicator_of_mem h, indicator_of_mem h]; ring
    · rw [indicator_of_notMem h, indicator_of_notMem h]; ring
  have hI : Ioi (0 : ℝ) ∩ Ioo 0 t = Ioo 0 t :=
    inter_eq_self_of_subset_right fun x hx => mem_Ioi.2 hx.1
  rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Ioo, hI,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => π * mas (r ^ 2)) (fun r _ => ?_)
      (Continuous.intervalIntegrable (by have := contDiff_gam.continuous; fun_prop) _ _)]
  · rw [zero_pow two_ne_zero, mas_of_le (u := 0) (by norm_num)]; ring
  · have h := ((hasDerivAt_mas (r ^ 2)).comp r (hasDerivAt_pow 2 r)).const_mul π
    refine h.congr_deriv ?_
    simp; ring

theorem mas_of_ge {u : ℝ} (h : 4 ≤ u) : mas u = 0 := by
  have ht : 2 ≤ √u := Real.le_sqrt_of_sq_le (by linarith)
  have h1 := integral_ball_sub (t := √u) (by linarith)
  rw [Real.sq_sqrt (by linarith)] at h1
  have hs : ∀ s : ℝ, 0 < s → s ≤ 2 → ∀ x ∉ ball (0 : Plane) √u, ringDensity s x = 0 := by
    intro s hs hs2 x hx
    refine (isTest_ringDensity hs).eq_zero_of_notMem fun h' => hx ?_
    exact mem_ball.2 (h'.2.trans_le (hs2.trans ht))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [hs 1 one_pos (by norm_num) x hx, hs 2 two_pos le_rfl x hx, sub_zero],
    integral_sub ((contDiff_ringDensity 1).continuous.integrable_of_hasCompactSupport
      (isTest_ringDensity one_pos).compact)
      ((contDiff_ringDensity 2).continuous.integrable_of_hasCompactSupport
      (isTest_ringDensity two_pos).compact), integral_ringDensity one_pos,
    integral_ringDensity two_pos, sub_self] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left Real.pi_ne_zero

/-- `Q(u) = M(u) / u`. -/
@[expose] noncomputable def quo (u : ℝ) : ℝ := mas u / u

theorem contDiff_quo : ContDiff ℝ (⊤ : ℕ∞) quo := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases h : u < 1 / 3
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with v hv
    rw [quo, mas_of_le hv.le, zero_div]
  · exact contDiff_mas.contDiffAt.div contDiffAt_id (by show u ≠ 0; intro h0; linarith)

theorem mul_quo (u : ℝ) : u * quo u = mas u := by
  rcases eq_or_ne u 0 with rfl | h
  · rw [mas_of_le (by norm_num), zero_mul]
  · rw [quo, mul_div_cancel₀ _ h]

theorem quo_of_le {u : ℝ} (h : u ≤ 1 / 3) : quo u = 0 := by rw [quo, mas_of_le h, zero_div]

theorem quo_of_ge {u : ℝ} (h : 4 ≤ u) : quo u = 0 := by rw [quo, mas_of_ge h, zero_div]

/-- The profile of the potential, `P(u) = ¼ ∫_u^4 Q`. -/
@[expose] noncomputable def prof (u : ℝ) : ℝ := -(1 / 4 * ∫ v in (4 : ℝ)..u, quo v)

theorem hasDerivAt_prof (u : ℝ) : HasDerivAt prof (-(1 / 4 * quo u)) u :=
  ((contDiff_quo.continuous.integral_hasStrictDerivAt 4 u).hasDerivAt.const_mul (1 / 4)).neg

theorem contDiff_prof : ContDiff ℝ (⊤ : ℕ∞) prof := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u => (hasDerivAt_prof u).differentiableAt, ?_⟩
  rw [show deriv prof = _ from funext fun u => (hasDerivAt_prof u).deriv]
  exact (contDiff_const.mul contDiff_quo).neg

theorem prof_of_ge {u : ℝ} (h : 4 ≤ u) : prof u = 0 := by
  rw [prof, intervalIntegral.integral_congr (g := fun _ => 0) fun v hv => ?_]
  · simp
  · rw [uIcc_of_le h] at hv
    exact quo_of_ge hv.1

theorem prof_of_le {u : ℝ} (h0 : 0 ≤ u) (h : u ≤ 1 / 3) : prof u = prof 0 := by
  have hq := fun a b => contDiff_quo.continuous.intervalIntegrable (μ := volume) a b
  have e : ∫ v in (0 : ℝ)..u, quo v = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun v hv => ?_]
    · simp
    · rw [uIcc_of_le h0] at hv
      exact quo_of_le (hv.2.trans h)
  rw [prof, prof, ← intervalIntegral.integral_add_adjacent_intervals (hq 4 0) (hq 0 u), e, add_zero]

/-- The potential is `P(|y|²)`. -/
theorem ringPotential_one (y : Plane) : ringPotential 1 y = prof (‖y‖ ^ 2) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => prof (t ^ 2)) (-(1 / 2 * (t * quo (t ^ 2)))) t :=
    fun t => by
      have h := (hasDerivAt_prof (t ^ 2)).comp t (hasDerivAt_pow 2 t)
      refine h.congr_deriv ?_
      simp; ring
  have hc : Continuous fun t : ℝ => -(1 / 2 * (t * quo (t ^ 2))) := by
    have := contDiff_quo.continuous; fun_prop
  have hi : IntegrableOn (fun t : ℝ => -(1 / 2 * (t * quo (t ^ 2)))) (Ioi ‖y‖) := by
    refine Integrable.integrableOn (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun t ht => ?_))
    rw [quo_of_ge, mul_zero, mul_zero, neg_zero]
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h <;> nlinarith
  have hl : Tendsto (fun t : ℝ => prof (t ^ 2)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with t ht
    rw [prof_of_ge (by nlinarith)]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hi hl
  rw [integral_neg, zero_sub, neg_inj] at h
  rw [← h, ringPotential]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := (norm_nonneg y).trans_lt ht
  simp only [mul_one]
  rw [integral_ball_sub ht0, ← mul_quo]
  have := Real.pi_ne_zero
  field_simp

end PlanarDrift.RatiosA
