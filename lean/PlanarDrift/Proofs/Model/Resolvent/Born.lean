module

public import PlanarDrift.Proofs.Model.Resolvent.Positive
public import PlanarDrift.Statements.Model.Resolvent

/-! Target `Resolvent.Born` (§5.1): the series of `(θ+𝓛)⁻¹` at the base length. The sum is
nonnegative almost everywhere by `bornKer_nonneg_ae`, and it is continuous away from the pole. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace Res

variable {η Λ : ℝ} {b : Plane → Plane}

theorem continuous_integral_stepKer (hB : IsBase η Λ b) {F : Plane → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ z, |F z| ≤ C) : Continuous fun y => ∫ z, F z * stepKer η b Λ z y := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hb : ∀ z, ‖(-(F z * η)) • b z‖ ≤ C * η := fun z => by
    rw [norm_smul, norm_neg, norm_mul, Real.norm_of_nonneg hB.eta_nonneg]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hB.eta_nonneg) (hB.norm_le z) |>.trans
      (mul_le_mul_of_nonneg_right (hC z) hB.eta_nonneg)
  have h := (Kernels.conv_bounded (innerSL ℝ) (fun k e => norm_inner_le_norm k e)
    (Kernels.integrable_gradient_yukawa hB.pos)
    ((hF.mul_const η).neg.smul hB.meas).aestronglyMeasurable (.of_forall hb)).1.continuous
  refine h.congr fun y => integral_congr_ae (.of_forall fun z => ?_)
  have e : ∇ (yukawa Λ) (z - y) = -∇ (yukawa Λ) (y - z) := by
    rw [← gradient_yukawa_neg, neg_sub]
  change ⟪∇ (yukawa Λ) (y - z), (-(F z * η)) • b z⟫ = F z * stepKer η b Λ z y
  rw [stepKer, e, inner_smul_right, inner_neg_right, real_inner_comm]
  ring

theorem measurable_stepKer_left (hB : IsBase η Λ b) (y : Plane) :
    Measurable fun z => stepKer η b Λ z y :=
  measurable_uncurry_comp (measurable_stepKer hB.meas) measurable_id measurable_const

theorem continuous_bornTerm_one (hB : IsBase η Λ b) (x : Plane) :
    Continuous fun y => bornTerm η b Λ 1 x y := by
  have hA : Measurable fun z => yukawa Λ (x - z) :=
    (measurable_yukawa Λ).comp (measurable_const.sub measurable_id)
  have hA0 : ∀ z, 0 ≤ yukawa Λ (x - z) := fun z => Kernels.yukawa_nonneg Λ _
  -- products with powers of the kernel are integrable
  have hp : ∀ p : ℕ, 1 ≤ p → ∃ M : ℝ, 0 ≤ M ∧ ∀ y,
      ∫⁻ z, ‖yukawa Λ (x - z)‖ₑ ^ p * ‖stepKer η b Λ z y‖ₑ ≤ ENNReal.ofReal M := by
    intro p hp
    have h1 : ∫⁻ v, (‖yukawa Λ v‖ₑ ^ p) ^ (3 : ℝ) < ∞ := by
      have := lintegral_yukawa_rpow_lt_top hB.pos (p := p * 3)
        (by have : (1 : ℝ) ≤ p := by exact_mod_cast hp
            linarith)
      simpa only [ENNReal.rpow_mul, ENNReal.rpow_natCast] using this
    have h2 := ENNReal.add_lt_top.2 ⟨h1, lintegral_grad_rpow_lt_top hB⟩
    refine ⟨((∫⁻ v, (‖yukawa Λ v‖ₑ ^ p) ^ (3 : ℝ)) + ∫⁻ v, ENNReal.ofReal
      (η * ‖∇ (yukawa Λ) v‖) ^ (3 / 2 : ℝ)).toReal, ENNReal.toReal_nonneg, fun y => ?_⟩
    rw [ENNReal.ofReal_toReal h2.ne]
    refine le_trans (lintegral_mono fun z => mul_le_mul_right (enorm_stepKer_le hB z y) _) ?_
    exact lintegral_mul_le_young (f := fun v => ‖yukawa Λ v‖ₑ ^ p)
      (g := fun v => ENNReal.ofReal (η * ‖∇ (yukawa Λ) v‖))
      ((measurable_yukawa Λ).enorm.pow_const p) x y
  have hi : ∀ p : ℕ, 1 ≤ p → ∀ y,
      Integrable fun z => yukawa Λ (x - z) ^ p * stepKer η b Λ z y := by
    intro p hp1 y
    obtain ⟨M, -, hM⟩ := hp p hp1
    refine ⟨((hA.pow_const p).mul (measurable_stepKer_left hB y)).aestronglyMeasurable, ?_⟩
    refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) ((hM y).trans_lt ENNReal.ofReal_lt_top)
    rw [enorm_mul, enorm_pow]
  obtain ⟨M, hM0, hM⟩ := hp 2 (by norm_num)
  have hM' : ∀ y, ∫ z, ‖yukawa Λ (x - z) ^ 2 * stepKer η b Λ z y‖ ≤ M := fun y => by
    rw [integral_norm_eq_lintegral_enorm (hi 2 (by norm_num) y).aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hM0 (le_trans (le_of_eq ?_) (hM y))
    exact lintegral_congr fun z => by rw [enorm_mul, enorm_pow]
  have hu : TendstoUniformly
      (fun (N : ℕ) y => ∫ z, min (yukawa Λ (x - z)) (N + 1) * stepKer η b Λ z y)
      (fun y => ∫ z, yukawa Λ (x - z) * stepKer η b Λ z y) atTop := by
    have hle : ∀ (N : ℕ) y, dist (∫ z, yukawa Λ (x - z) * stepKer η b Λ z y)
        (∫ z, min (yukawa Λ (x - z)) (N + 1) * stepKer η b Λ z y) ≤ M / (N + 1) := by
      intro N y
      have hN : (0 : ℝ) < N + 1 := by positivity
      have i1 : Integrable fun z => yukawa Λ (x - z) * stepKer η b Λ z y := by
        simpa using hi 1 le_rfl y
      have i2 : Integrable fun z => min (yukawa Λ (x - z)) (N + 1) * stepKer η b Λ z y := by
        refine i1.mono ((hA.min measurable_const).mul
          (measurable_stepKer_left hB y)).aestronglyMeasurable (.of_forall fun z => ?_)
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (hA0 z),
          Real.norm_of_nonneg (le_min (hA0 z) hN.le)]
        gcongr
        exact min_le_left _ _
      rw [dist_eq_norm, ← integral_sub i1 i2]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine le_trans ?_ (div_le_div_of_nonneg_right (hM' y) hN.le)
      rw [← integral_div]
      refine integral_mono (i1.sub i2).norm ((hi 2 (by norm_num) y).norm.div_const _) fun z => ?_
      simp only [← sub_mul, norm_mul, mul_div_right_comm]
      gcongr
      rw [Real.norm_of_nonneg (by linarith [min_le_left (yukawa Λ (x - z)) (N + 1 : ℝ)]),
        Real.norm_of_nonneg (by positivity), le_div_iff₀ hN]
      rcases le_total (yukawa Λ (x - z)) (N + 1) with h1 | h1
      · rw [min_eq_left h1, sub_self, zero_mul]; positivity
      · rw [min_eq_right h1]
        nlinarith [hA0 z]
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht : Tendsto (fun N : ℕ => M / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    filter_upwards [ht.eventually_lt_const hε] with N hN y
    exact (hle N y).trans_lt hN
  have hc := hu.continuous (Frequently.of_forall fun N => continuous_integral_stepKer hB
    (hA.min measurable_const) (C := N + 1) fun z => by
      rw [abs_of_nonneg (le_min (hA0 z) (by positivity))]; exact min_le_right _ _)
  exact hc.neg

theorem continuous_bornTerm_succ (hB : IsBase η Λ b) (n : ℕ) (x : Plane) :
    Continuous fun y => bornTerm η b Λ (n + 1) x y := by
  cases n with
  | zero => exact continuous_bornTerm_one hB x
  | succ n =>
    obtain ⟨M, -, hM⟩ := exists_bornTerm_succ_le hB
    exact (continuous_integral_stepKer hB (measurable_uncurry_comp
      (measurable_bornTerm hB.meas (n + 1)) measurable_const measurable_id)
      fun z => hM n x z).neg

theorem bornKer_nonneg (hB : IsBase η Λ b) {x y : Plane} (hxy : x ≠ y) :
    0 ≤ bornKer η b Λ x y := by
  obtain ⟨M, -, hM⟩ := exists_bornTerm_succ_le hB
  have hc : ContinuousAt (fun y => bornKer η b Λ x y) y := by
    have e : (fun y => bornKer η b Λ x y) =
        fun y => yukawa Λ (x - y) + ∑' n, bornTerm η b Λ (n + 1) x y :=
      funext fun y => (summable_bornTerm hB x y).tsum_eq_zero_add
    rw [e]
    refine ContinuousAt.add ?_ ?_
    · have h1 : ContinuousAt (yukawa Λ) (x - y) :=
        (Kernels.contDiffOn_yukawa hB.pos).continuousOn.continuousAt
          (Kernels.isOpen_compl_zero.mem_nhds (sub_ne_zero.2 hxy))
      exact h1.comp (f := fun y => x - y) (by fun_prop)
    · exact (continuous_tsum (fun n => continuous_bornTerm_succ hB n x)
        (summable_pi_div_eight.mul_left M) fun n y => hM n x y).continuousAt
  by_contra! hlt
  have hd : Dense {y | 0 ≤ bornKer η b Λ x y} := Measure.dense_of_ae (bornKer_nonneg_ae hB x)
  obtain ⟨z, hz1, hz2⟩ := ((mem_closure_iff_frequently.1 (hd y)).and_eventually
    (hc.eventually_lt_const hlt)).exists
  exact absurd hz2 (not_lt.2 hz1)

end Res

/-- `x.model.res.kernel`: the series of `(θ+𝓛)⁻¹` at the base length, §5.1. -/
theorem Resolvent.Born.proof : Resolvent.Born.Stmt := by
  intro η θ b h1 h2 h3 h4 h5
  have hB : Res.IsBase η θ b := ⟨h1, h2, h3, h4, h5⟩
  exact ⟨Res.measurable_bornTerm h4, Res.integrable_bornTerm_right hB,
    Res.integrable_bornTerm_left hB, fun x y =>
      ⟨Res.summable_bornTerm hB x y, fun hxy => Res.bornKer_nonneg hB hxy⟩⟩

end PlanarDrift
