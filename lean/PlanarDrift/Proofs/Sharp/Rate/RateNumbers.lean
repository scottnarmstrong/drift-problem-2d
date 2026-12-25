module

public import PlanarDrift.Proofs.Sharp.Basic
public import PlanarDrift.Statements.Sharp.Rate

/-! `Sharp.RateNumbers`: the numbers `D_r`, `g_r^{1/2}` and `σ = ā_{r₀}` of Section 13 along the
powers of two, §13.3 and §13.3. All three follow from `g_{2ⁿ} = (g₀⁻¹ + log 2ⁿ)⁻¹`. -/

public section

open MeasureTheory Filter Topology

namespace PlanarDrift

namespace RateNumbers

private theorem tendsto_div_add (c : ℝ) : Tendsto (fun x : ℝ => x / (c + x)) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => (c / x + 1)⁻¹) atTop (𝓝 ((0 + 1)⁻¹)) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).add_const 1).inv₀ (by norm_num)
  rw [zero_add, inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [div_add_one hx.ne', inv_div]

private theorem tendsto_log_add_div_log {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun x : ℝ => Real.log (c + x) / Real.log x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => Real.log (c / x + 1)) atTop (𝓝 (Real.log (0 + 1))) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).add_const 1).log (by norm_num)
  have h2 := (h1.div_atTop Real.tendsto_log_atTop).const_add 1
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx0 : 0 < x := by linarith
  have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have e : c + x = x * (c / x + 1) := by field_simp
  have h3 : 0 < c / x + 1 := by positivity
  rw [e, Real.log_mul hx0.ne' h3.ne', add_div, div_self hl]

private theorem tendsto_D {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun x : ℝ => √((c + x)⁻¹ * Real.log ((c + x)⁻¹)⁻¹) / √(Real.log x / x)) atTop
      (𝓝 1) := by
  have h := ((tendsto_div_add c).mul (tendsto_log_add_div_log hc)).sqrt
  rw [mul_one, Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  rw [← Real.sqrt_div' _ (div_nonneg hl.le hx0.le), inv_inv]
  congr 1
  field_simp

private theorem tendsto_sqrt_g {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun x : ℝ => √((c + x)⁻¹) / √(Real.log x / x)) atTop (𝓝 0) := by
  have h := ((tendsto_div_add c).div_atTop Real.tendsto_log_atTop).sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  rw [← Real.sqrt_div' _ (div_nonneg hl.le hx0.le)]
  congr 1
  field_simp

private theorem tendsto_root_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ => ((c + Real.log y)⁻¹) ^ (1 / 10 : ℝ) * y) atTop atTop := by
  have h1 : Tendsto (fun y : ℝ => c / y + Real.log y / y) atTop (𝓝 (0 + 0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  rw [add_zero] at h1
  have h2 : Tendsto (fun y : ℝ => (c + Real.log y) / y) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h1.congr fun y => (add_div _ _ _).symm, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with y hy
    have := Real.log_nonneg hy
    exact div_pos (by linarith) (by linarith)
  have h3 := h2.inv_tendsto_nhdsGT_zero
  refine tendsto_atTop_mono' _ ?_ h3
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with y hy hl
  have hd : 1 ≤ c + Real.log y := by linarith
  have hg : (c + Real.log y)⁻¹ ≤ ((c + Real.log y)⁻¹) ^ (1 / 10 : ℝ) :=
    Real.self_le_rpow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd) (by norm_num)
  rw [Pi.inv_apply, inv_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right hg (by linarith)

end RateNumbers

open RateNumbers in
/-- The numbers of Section 13 along the powers of two, §13.3 and §13.3. -/
theorem Sharp.RateNumbers.proof : Sharp.RateNumbers.Stmt := by
  intro μ hμ Q η A Cst P hQ hη S hS
  subst hS
  set c : ℝ := (η ^ 2 * Q / (4 * Real.pi))⁻¹ with hcdef
  have hc : 0 < c := by
    have := Real.pi_pos
    positivity
  have hL : Tendsto (fun n : ℕ => Real.log ((2 : ℝ) ^ n)) atTop atTop :=
    Real.tendsto_log_atTop.comp SharpBasic.tendsto_two_pow
  have hg : ∀ n : ℕ, (⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).g =
      (c + Real.log ((2 : ℝ) ^ n))⁻¹ := fun n => by
    have h1 : max 1 ((2 : ℝ) ^ n) = 2 ^ n := max_eq_right (one_le_pow₀ one_le_two)
    simp only [Scales.g, coupling, idealCoupling, h1, hcdef]
  refine ⟨?_, ?_, fun ahom hlim => ?_⟩
  · refine ((tendsto_D hc.le).comp hL).congr fun n => ?_
    simp only [Function.comp_apply, Scales.D, rateSize, hg]
  · refine ((tendsto_sqrt_g hc.le).comp hL).congr fun n => ?_
    simp only [Function.comp_apply, rateSize, hg]
  · have hr : Tendsto (fun n : ℕ => (⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).r₀)
        atTop atTop := by
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (tendsto_nat_floor_atTop.comp ((tendsto_root_mul hc).comp SharpBasic.tendsto_two_pow))
      refine h.congr fun n => ?_
      simp only [Function.comp_apply, Scales.r₀, hg]
    exact hlim.comp hr

end PlanarDrift
