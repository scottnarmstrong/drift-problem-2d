module

public import PlanarDrift.Proofs.Sharp.Iterated.Numbers
public import PlanarDrift.Proofs.Residual.Params.Params

/-! `Sharp.Strength`, §13.2: `η² Q_{r₀} = 4π ā_{r₀}² ĝ_{r₀} = (4π ā² + o(1)) g`. Proposition 4.3
(`Flow.Running`) compares `ĝ_{r₀}` with `g_{r₀}`, and `g_r⁻¹ - g_{r₀}⁻¹ = log(1/h)`. -/

public section

open MeasureTheory Filter Set Topology Real

namespace PlanarDrift

namespace SharpStrength

/-- `ĝ / g_{r₀} → 1`, if `|ĝ⁻¹ - g_{r₀}⁻¹| ≤ C g_{r₀}^{-9/10}` and `g_{r₀} → 0`. -/
lemma tendsto_running_ratio {x y : ℕ → ℝ} {C : ℝ} (hy : Tendsto y atTop (𝓝[>] 0))
    (h : ∀ᶠ n in atTop, |(x n)⁻¹ - (y n)⁻¹| ≤ C * y n ^ (-(9 / 10) : ℝ)) :
    Tendsto (fun n => x n * (y n)⁻¹) atTop (𝓝 1) := by
  have hsmall : Tendsto (fun n => C * y n ^ (1 / 10 : ℝ)) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C ?_
    have h1 := (continuousAt_rpow_const 0 (1 / 10) (Or.inr (by norm_num))).tendsto
    rw [zero_rpow (by norm_num)] at h1
    exact h1.comp (hy.mono_right nhdsWithin_le_nhds)
  rw [mul_zero] at hsmall
  have h1 : Tendsto (fun n => y n * (x n)⁻¹ - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [h, hy.eventually eventually_pos] with n hn hpos
    have e1 : y n * (x n)⁻¹ - 1 = y n * ((x n)⁻¹ - (y n)⁻¹) := by
      rw [mul_sub, mul_inv_cancel₀ hpos.ne']
    have e2 : y n * y n ^ (-(9 / 10) : ℝ) = y n ^ (1 / 10 : ℝ) := by
      nth_rewrite 1 [← rpow_one (y n)]
      rw [← rpow_add hpos]; norm_num
    rw [Real.norm_eq_abs, e1, abs_mul, abs_of_pos hpos]
    calc y n * |(x n)⁻¹ - (y n)⁻¹| ≤ y n * (C * y n ^ (-(9 / 10) : ℝ)) :=
          mul_le_mul_of_nonneg_left hn hpos.le
      _ = C * y n ^ (1 / 10 : ℝ) := by rw [← e2]; ring
  have h2 : Tendsto (fun n => y n * (x n)⁻¹) atTop (𝓝 1) := by
    have := h1.add_const 1
    simpa using this
  have h3 := h2.inv₀ one_ne_zero
  rw [inv_one] at h3
  refine h3.congr fun n => ?_
  rw [mul_inv, inv_inv, mul_comm]

/-- `g_r / g_{r₀} → 1`. -/
lemma tendsto_coupling_ratio {S : ℝ → Scales} {C η Q : ℝ}
    (hr : ∀ r, (S r).r = r) (hg : ∀ r, (S r).g = coupling η Q r)
    (hreg : ∀ᶠ n : ℕ in atTop, Residual.IsRegular (S (2 ^ n)) C 1)
    (hr₀ : ∀ᶠ n : ℕ in atTop, 1 ≤ (S (2 ^ n)).r₀) :
    Tendsto (fun n : ℕ => (S (2 ^ n)).g * (coupling η Q (S (2 ^ n)).r₀)⁻¹) atTop (𝓝 1) := by
  have hgt : Tendsto (fun n : ℕ => (S (2 ^ n)).g) atTop (𝓝[>] 0) := by
    simp only [hg]
    exact (SharpNumbers.tendsto_coupling η Q).comp SharpBasic.tendsto_two_pow
  have hgt0 := hgt.mono_right nhdsWithin_le_nhds
  have hsmall : Tendsto (fun n : ℕ => (S (2 ^ n)).g * log 2 +
      -(log (S (2 ^ n)).g * (S (2 ^ n)).g ^ (1 : ℝ)) * (1 / 10)) atTop
      (𝓝 (0 * log 2 + -0 * (1 / 10))) :=
    (hgt0.mul_const _).add
      (((tendsto_log_mul_rpow_nhdsGT_zero one_pos).comp hgt).neg.mul_const _)
  rw [zero_mul, neg_zero, zero_mul, add_zero] at hsmall
  have h1 : Tendsto (fun n : ℕ => (S (2 ^ n)).g * (coupling η Q (S (2 ^ n)).r₀)⁻¹ - 1) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [hreg, hr₀] with n h h1
    set T := S (2 ^ n) with hT
    have er : T.r = 2 ^ n := hr _
    have eg : T.g = coupling η Q (2 ^ n) := hg _
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    have hr0 : (0 : ℝ) < 2 ^ n := zero_lt_one.trans_le h2n
    have hg0 := h.g_pos
    have hr₀0 : 0 < T.r₀ := zero_lt_one.trans_le h1
    have hh0 : 0 < T.h := by
      rw [Scales.h, er]; exact div_pos hr₀0 hr0
    have hh1 : T.h ≤ 1 := h.h_le.trans (rpow_le_one hg0.le h.g_le (by norm_num))
    have hlogh : log T.h = log T.r₀ - log (2 ^ n) := by
      rw [Scales.h, er, log_div hr₀0.ne' hr0.ne']
    have e1 : (coupling η Q T.r₀)⁻¹ = T.g⁻¹ + log T.h := by
      rw [coupling_inv h1, eg, coupling_inv h2n, hlogh]; ring
    have e2 : T.g * (coupling η Q T.r₀)⁻¹ - 1 = T.g * log T.h := by
      rw [e1, mul_add, mul_inv_cancel₀ hg0.ne']; ring
    have h3 : -log T.h ≤ log 2 + -log T.g * (1 / 10) := by
      have := log_le_log (div_pos (rpow_pos_of_pos hg0 _) two_pos) h.le_h
      rw [log_div (rpow_pos_of_pos hg0 _).ne' two_ne_zero, log_rpow hg0] at this
      linarith
    rw [Real.norm_eq_abs, e2, abs_mul, abs_of_pos hg0, abs_of_nonpos (log_nonpos hh0.le hh1),
      rpow_one]
    calc T.g * -log T.h ≤ T.g * (log 2 + -log T.g * (1 / 10)) :=
          mul_le_mul_of_nonneg_left h3 hg0.le
      _ = _ := by ring
  have := h1.add_const 1
  simpa using this

end SharpStrength

open SharpStrength SharpNumbers in
/-- `Sharp.Strength`, §13.2, from p.flow. -/
theorem Sharp.Strength.proof_of (hF : Flow.Running.Stmt) : Sharp.Strength.Stmt := by
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨C, hC, hpar⟩ := Residual.Params.proof_of hF μ Q hμ
  obtain ⟨CF, PF, hflow⟩ := hF μ Q hμ
  refine ⟨100, fun A hA => ?_⟩
  have h2 : AtAllLengths μ Q A fun S => ∀ s : ℝ, 1 ≤ s → coupling (S 1).η Q s ≤ 1 →
      |(runningCoupling μ (S 1).η s)⁻¹ - (coupling (S 1).η Q s)⁻¹| ≤
        CF * coupling (S 1).η Q s ^ (-(9 / 10) : ℝ) := by
    refine ⟨PF, fun Cst P hCst hP => ?_⟩
    obtain ⟨η₀, hη₀, h⟩ := hflow Cst P hCst hP
    refine ⟨η₀, hη₀, fun η hη hI s hs hs1 => ?_⟩
    have hg := coupling_pos hη.1 hQ s
    exact (h η hη s hs (hI s hs) s s hs le_rfl (le_mul_of_one_le_left (by linarith)
      (one_le_rpow_of_pos_of_le_one_of_nonpos hg hs1 (by norm_num)))).2.1
  refine SharpFrame.atAll_mono (SharpFrame.atAll_and
    (SharpFrame.atAll_of_standing (hpar A 1 hA one_pos)) h2) ?_
  rintro Cst P η _ hη _ ⟨hreg, hcomp⟩ ahom hlim
  set S : ℝ → Scales := fun r => ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩ with hS
  have hr₀ : Tendsto (fun n : ℕ => (S (2 ^ n)).r₀) atTop atTop :=
    tendsto_r₀ hC (fun _ => rfl) hreg
  have hr₀1 := hr₀.eventually_ge_atTop 1
  have hy : Tendsto (fun n : ℕ => coupling η Q (S (2 ^ n)).r₀) atTop (𝓝[>] 0) :=
    (tendsto_coupling η Q).comp hr₀
  have ha : Tendsto (fun n : ℕ => runningDiffusivity μ η (S (2 ^ n)).r₀) atTop (𝓝 ahom) :=
    hlim.comp hr₀
  have hx : Tendsto (fun n : ℕ => runningCoupling μ η (S (2 ^ n)).r₀ *
      (coupling η Q (S (2 ^ n)).r₀)⁻¹) atTop (𝓝 1) := by
    refine tendsto_running_ratio (C := CF) hy ?_
    filter_upwards [hr₀1, hy.eventually (eventually_le one_pos)] with n h1 h3
    exact hcomp _ h1 h3
  have hz : Tendsto (fun n : ℕ => (S (2 ^ n)).g * (coupling η Q (S (2 ^ n)).r₀)⁻¹) atTop
      (𝓝 1) :=
    tendsto_coupling_ratio (fun _ => rfl) (fun _ => rfl) hreg hr₀1
  have hlimit := ((ha.pow 2).const_mul (4 * π)).mul (hx.mul (hz.inv₀ one_ne_zero))
  rw [inv_one, mul_one, mul_one] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [hreg, hy.eventually eventually_pos] with n h hpos
  have hσ : 0 < runningDiffusivity μ η (S (2 ^ n)).r₀ :=
    lt_of_lt_of_le (by norm_num) h.σ_mem.1
  have hg := h.g_pos
  change _ = η ^ 2 * runningStrength μ η (S (2 ^ n)).r₀ / (S (2 ^ n)).g
  rw [runningCoupling, mul_inv, inv_inv]
  have hπ := pi_pos
  field_simp

end PlanarDrift
