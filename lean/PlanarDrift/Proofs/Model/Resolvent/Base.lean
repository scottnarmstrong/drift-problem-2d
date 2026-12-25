module

public import PlanarDrift.Proofs.Bg.Kernels.YukawaConv
public import PlanarDrift.Proofs.Bg.Spaces.Isometry
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! The terms of the first series of the resolvent, §5.1: measurability, the bound in `L¹` in
each variable, and the pointwise bound for `n ≥ 1`, also with an exponential weight. Used for
`Resolvent.Born` and `Resolvent.Kernel`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Res

/-- The base length: the drift is at most a quarter of `√Λ`. -/
structure IsBase (η Λ : ℝ) (b : Plane → Plane) : Prop where
  eta_nonneg : 0 ≤ η
  pos : 0 < Λ
  small : 16 * η ^ 2 ≤ Λ
  meas : Measurable b
  norm_le : ∀ x, ‖b x‖ ≤ 1

variable {η Λ : ℝ} {b : Plane → Plane}

theorem measurable_yukawa (Λ : ℝ) : Measurable (yukawa Λ) := by
  have h : StronglyMeasurable fun p : Plane × ℝ => Real.exp (-(Λ * p.2)) * heat p.2 p.1 := by
    refine Measurable.stronglyMeasurable (Measurable.mul (by fun_prop) ?_)
    exact Kernels.measurable_heat.comp measurable_swap
  exact (h.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

theorem measurable_gradient_yukawa (Λ : ℝ) : Measurable (∇ (yukawa Λ)) :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.measurable.comp (measurable_fderiv ℝ _)

theorem gradient_yukawa_neg (Λ : ℝ) (x : Plane) :
    ∇ (yukawa Λ) (-x) = -∇ (yukawa Λ) x := by
  have h : (fun y => yukawa Λ (-y)) = yukawa Λ := funext (Kernels.yukawa_neg Λ)
  have h1 := Spaces.gradient_comp_isometry (LinearIsometryEquiv.neg ℝ) (yukawa Λ) x
  simp only [LinearIsometryEquiv.coe_neg, LinearIsometryEquiv.symm_neg, h] at h1
  rw [h1, neg_neg]

theorem IsBase.eta_le (h : IsBase η Λ b) : η ≤ √Λ / 4 := by
  have : 4 * η ≤ √Λ := Real.le_sqrt_of_sq_le (by nlinarith [h.small])
  linarith

/-- The kernel of `-(η b·∇A)`, without the sign. -/
@[expose] noncomputable def stepKer (η : ℝ) (b : Plane → Plane) (Λ : ℝ) (z y : Plane) : ℝ :=
  η * ⟪b z, ∇ (yukawa Λ) (z - y)⟫

theorem bornTerm_succ (n : ℕ) (x y : Plane) :
    bornTerm η b Λ (n + 1) x y = -∫ z, bornTerm η b Λ n x z * stepKer η b Λ z y := (rfl)

theorem measurable_uncurry_comp {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    {F : Plane → Plane → E} (hF : Measurable (Function.uncurry F)) {u v : α → Plane}
    (hu : Measurable u) (hv : Measurable v) : Measurable fun a => F (u a) (v a) :=
  hF.comp (hu.prodMk hv)

theorem measurable_stepKer (hb : Measurable b) :
    Measurable (Function.uncurry (stepKer η b Λ)) := by
  have h1 : Measurable fun p : Plane × Plane => ∇ (yukawa Λ) (p.1 - p.2) :=
    (measurable_gradient_yukawa Λ).comp (measurable_fst.sub measurable_snd)
  exact ((hb.comp measurable_fst).inner h1).const_mul η

theorem measurable_bornTerm (hb : Measurable b) (n : ℕ) :
    Measurable (Function.uncurry (bornTerm η b Λ n)) := by
  induction n with
  | zero => exact (measurable_yukawa Λ).comp (measurable_fst.sub measurable_snd)
  | succ n ih =>
    have h : Measurable fun p : (Plane × Plane) × Plane =>
        bornTerm η b Λ n p.1.1 p.2 * stepKer η b Λ p.2 p.1.2 :=
      (measurable_uncurry_comp ih measurable_fst.fst measurable_snd).mul
        (measurable_uncurry_comp (measurable_stepKer hb) measurable_snd measurable_fst.snd)
    exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg

theorem enorm_stepKer_le (h : IsBase η Λ b) (z y : Plane) :
    ‖stepKer η b Λ z y‖ₑ ≤ ENNReal.ofReal (η * ‖∇ (yukawa Λ) (z - y)‖) := by
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [stepKer, norm_mul, Real.norm_of_nonneg h.eta_nonneg]
  have := h.eta_nonneg
  gcongr
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (h.norm_le z))

/-! ### Integrals over one variable -/

theorem lintegral_sub_right (f : Plane → ℝ≥0∞) (y : Plane) :
    ∫⁻ x, f (x - y) = ∫⁻ x, f x := lintegral_sub_right_eq_self f y

theorem lintegral_sub_left (f : Plane → ℝ≥0∞) (x : Plane) :
    ∫⁻ y, f (x - y) = ∫⁻ y, f y := lintegral_sub_left_eq_self f x

theorem lintegral_grad_le (h : IsBase η Λ b) :
    ∫⁻ v, ENNReal.ofReal (η * ‖∇ (yukawa Λ) v‖) ≤ ENNReal.ofReal (Real.pi / 8) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((Kernels.integrable_gradient_yukawa h.pos).norm.const_mul η)
    (.of_forall fun v => mul_nonneg h.eta_nonneg (norm_nonneg _)), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs : 0 < √Λ := Real.sqrt_pos.2 h.pos
  calc η * ∫ v, ‖∇ (yukawa Λ) v‖ ≤ (√Λ / 4) * (Real.pi / 2 / √Λ) :=
        mul_le_mul h.eta_le (Kernels.integral_norm_gradient_yukawa_le h.pos)
          (integral_nonneg fun _ => norm_nonneg _) (by positivity)
    _ = Real.pi / 8 := by field_simp; norm_num

theorem lintegral_yukawa (hΛ : 0 < Λ) : ∫⁻ v, ‖yukawa Λ v‖ₑ = ENNReal.ofReal Λ⁻¹ := by
  rw [← Kernels.integral_yukawa hΛ, ofReal_integral_eq_lintegral_ofReal
    (Kernels.integrable_yukawa hΛ) (.of_forall fun v => Kernels.yukawa_nonneg Λ v)]
  refine lintegral_congr fun v => ?_
  rw [← ofReal_norm, Real.norm_of_nonneg (Kernels.yukawa_nonneg Λ v)]

theorem enorm_bornTerm_succ_le (n : ℕ) (x y : Plane) : ‖bornTerm η b Λ (n + 1) x y‖ₑ ≤
    ∫⁻ z, ‖bornTerm η b Λ n x z‖ₑ * ‖stepKer η b Λ z y‖ₑ := by
  rw [bornTerm_succ, enorm_neg]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  simp only [enorm_mul]

theorem lintegral_stepKer_right (h : IsBase η Λ b) (z : Plane) :
    ∫⁻ y, ‖stepKer η b Λ z y‖ₑ ≤ ENNReal.ofReal (Real.pi / 8) :=
  (lintegral_mono fun y => enorm_stepKer_le h z y).trans <|
    (lintegral_sub_left (fun v => ENNReal.ofReal (η * ‖∇ (yukawa Λ) v‖)) z).le.trans
      (lintegral_grad_le h)

theorem lintegral_stepKer_left (h : IsBase η Λ b) (y : Plane) :
    ∫⁻ z, ‖stepKer η b Λ z y‖ₑ ≤ ENNReal.ofReal (Real.pi / 8) :=
  (lintegral_mono fun z => enorm_stepKer_le h z y).trans <|
    (lintegral_sub_right (fun v => ENNReal.ofReal (η * ‖∇ (yukawa Λ) v‖)) y).le.trans
      (lintegral_grad_le h)

theorem lintegral_bornTerm_right (h : IsBase η Λ b) (n : ℕ) (x : Plane) :
    ∫⁻ y, ‖bornTerm η b Λ n x y‖ₑ ≤ ENNReal.ofReal (Λ⁻¹ * (Real.pi / 8) ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one, ← lintegral_yukawa h.pos]
    exact (lintegral_sub_left (fun v => ‖yukawa Λ v‖ₑ) x).le
  | succ n ih =>
    have hm : Measurable fun p : Plane × Plane => bornTerm η b Λ n x p.2 :=
      measurable_uncurry_comp (measurable_bornTerm h.meas n) measurable_const measurable_snd
    calc ∫⁻ y, ‖bornTerm η b Λ (n + 1) x y‖ₑ
        ≤ ∫⁻ y, ∫⁻ z, ‖bornTerm η b Λ n x z‖ₑ * ‖stepKer η b Λ z y‖ₑ :=
          lintegral_mono fun y => enorm_bornTerm_succ_le n x y
      _ = ∫⁻ z, ∫⁻ y, ‖bornTerm η b Λ n x z‖ₑ * ‖stepKer η b Λ z y‖ₑ := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          exact hm.enorm.mul
            (measurable_uncurry_comp (measurable_stepKer h.meas) measurable_snd
              measurable_fst).enorm
      _ ≤ ∫⁻ z, ‖bornTerm η b Λ n x z‖ₑ * ENNReal.ofReal (Real.pi / 8) := by
          refine lintegral_mono fun z => ?_
          rw [lintegral_const_mul' _ _ enorm_ne_top]
          gcongr
          exact lintegral_stepKer_right h z
      _ ≤ ENNReal.ofReal (Λ⁻¹ * (Real.pi / 8) ^ n) * ENNReal.ofReal (Real.pi / 8) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          gcongr
      _ = _ := by
          have := h.pos
          rw [← ENNReal.ofReal_mul (by positivity), pow_succ, mul_assoc]

theorem lintegral_bornTerm_left (h : IsBase η Λ b) (n : ℕ) (y : Plane) :
    ∫⁻ x, ‖bornTerm η b Λ n x y‖ₑ ≤ ENNReal.ofReal (Λ⁻¹ * (Real.pi / 8) ^ n) := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero, mul_one, ← lintegral_yukawa h.pos]
    exact (lintegral_sub_right (fun v => ‖yukawa Λ v‖ₑ) y).le
  | succ n ih =>
    have hm := measurable_bornTerm (η := η) (Λ := Λ) h.meas n
    have hs : Measurable fun p : Plane × Plane => stepKer η b Λ p.2 y :=
      measurable_uncurry_comp (measurable_stepKer h.meas) measurable_snd measurable_const
    calc ∫⁻ x, ‖bornTerm η b Λ (n + 1) x y‖ₑ
        ≤ ∫⁻ x, ∫⁻ z, ‖bornTerm η b Λ n x z‖ₑ * ‖stepKer η b Λ z y‖ₑ :=
          lintegral_mono fun x => enorm_bornTerm_succ_le n x y
      _ = ∫⁻ z, ∫⁻ x, ‖bornTerm η b Λ n x z‖ₑ * ‖stepKer η b Λ z y‖ₑ := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          exact hm.enorm.mul hs.enorm
      _ ≤ ∫⁻ z, ENNReal.ofReal (Λ⁻¹ * (Real.pi / 8) ^ n) * ‖stepKer η b Λ z y‖ₑ := by
          refine lintegral_mono fun z => ?_
          rw [lintegral_mul_const' _ _ enorm_ne_top]
          gcongr
          exact ih z
      _ ≤ ENNReal.ofReal (Λ⁻¹ * (Real.pi / 8) ^ n) * ENNReal.ofReal (Real.pi / 8) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact lintegral_stepKer_left h y
      _ = _ := by
          have := h.pos
          rw [← ENNReal.ofReal_mul (by positivity), pow_succ, mul_assoc]

/-! ### Pointwise bounds -/

/-- The weight `e^{c|v|}`. -/
@[expose] noncomputable def expWeight (c : ℝ) (v : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (c * ‖v‖))

theorem measurable_expWeight (c : ℝ) : Measurable (expWeight c) := by
  unfold expWeight; fun_prop

theorem expWeight_ne_top (c : ℝ) (v : Plane) : expWeight c v ≠ ∞ := ENNReal.ofReal_ne_top

theorem expWeight_zero (v : Plane) : expWeight 0 v = 1 := by simp [expWeight]

theorem expWeight_le {c : ℝ} (hc : 0 ≤ c) (x z y : Plane) :
    expWeight c (x - y) ≤ expWeight c (x - z) * expWeight c (z - y) := by
  rw [expWeight, expWeight, expWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [← mul_add]
  gcongr
  exact norm_sub_le_norm_sub_add_norm_sub x z y

theorem bornTerm_weight_le (h : IsBase η Λ b) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (x y : Plane) :
    ‖bornTerm η b Λ (n + 1) x y‖ₑ * expWeight c (x - y) ≤
      ∫⁻ z, (‖bornTerm η b Λ n x z‖ₑ * expWeight c (x - z)) *
        (ENNReal.ofReal (η * ‖∇ (yukawa Λ) (z - y)‖) * expWeight c (z - y)) := by
  calc _ ≤ (∫⁻ z, ‖bornTerm η b Λ n x z‖ₑ * ‖stepKer η b Λ z y‖ₑ) * expWeight c (x - y) := by
        gcongr
        exact enorm_bornTerm_succ_le n x y
    _ = ∫⁻ z, ‖bornTerm η b Λ n x z‖ₑ * ‖stepKer η b Λ z y‖ₑ * expWeight c (x - y) :=
        (lintegral_mul_const' _ _ (expWeight_ne_top _ _)).symm
    _ ≤ _ := by
        refine lintegral_mono fun z => ?_
        rw [mul_mul_mul_comm]
        gcongr
        · exact enorm_stepKer_le h z y
        · exact expWeight_le hc x z y

/-- The bound of the terms `n ≥ 1`. `M` bounds the first of them, `q` is the mass of a step. -/
theorem bornTerm_succ_weight_le (h : IsBase η Λ b) {c : ℝ} (hc : 0 ≤ c) {M q : ℝ≥0∞}
    (hM : ∀ x y, ∫⁻ z, (‖yukawa Λ (x - z)‖ₑ * expWeight c (x - z)) *
        (ENNReal.ofReal (η * ‖∇ (yukawa Λ) (z - y)‖) * expWeight c (z - y)) ≤ M)
    (hq : ∫⁻ v, ENNReal.ofReal (η * ‖∇ (yukawa Λ) v‖) * expWeight c v ≤ q)
    (n : ℕ) (x y : Plane) :
    ‖bornTerm η b Λ (n + 1) x y‖ₑ * expWeight c (x - y) ≤ M * q ^ n := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero, mul_one]
    exact (bornTerm_weight_le h hc 0 x y).trans (hM x y)
  | succ n ih =>
    refine (bornTerm_weight_le h hc (n + 1) x y).trans ?_
    calc _ ≤ ∫⁻ z, (M * q ^ n) *
          (ENNReal.ofReal (η * ‖∇ (yukawa Λ) (z - y)‖) * expWeight c (z - y)) :=
          lintegral_mono fun z => mul_le_mul_left (ih z) _
      _ = (M * q ^ n) * ∫⁻ v, ENNReal.ofReal (η * ‖∇ (yukawa Λ) v‖) * expWeight c v := by
          rw [lintegral_const_mul]
          · congr 1
            exact lintegral_sub_right
              (fun v => ENNReal.ofReal (η * ‖∇ (yukawa Λ) v‖) * expWeight c v) y
          · have h1 := (measurable_gradient_yukawa Λ).comp (measurable_id.sub_const y)
            exact (h1.norm.const_mul η).ennreal_ofReal.mul
              ((measurable_expWeight c).comp (measurable_id.sub_const y))
      _ ≤ _ := by rw [pow_succ, ← mul_assoc]; gcongr

/-- Young's inequality for two translated functions. -/
theorem lintegral_mul_le_young {f g : Plane → ℝ≥0∞} (hf : Measurable f) (x y : Plane) :
    ∫⁻ z, f (x - z) * g (z - y) ≤ (∫⁻ v, f v ^ (3 : ℝ)) + ∫⁻ v, g v ^ (3 / 2 : ℝ) := by
  calc _ ≤ ∫⁻ z, (f (x - z) ^ (3 : ℝ) + g (z - y) ^ (3 / 2 : ℝ)) := by
        refine lintegral_mono fun z => ?_
        have hpq : (3 : ℝ).HolderConjugate (3 / 2) := by
          rw [Real.holderConjugate_iff]; norm_num
        refine (ENNReal.young_inequality (f (x - z)) (g (z - y)) hpq).trans ?_
        gcongr
        · exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by norm_num))
        · refine ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' ?_)
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ = _ := by
        have h1 : Measurable fun z => f (x - z) ^ (3 : ℝ) :=
          (hf.comp (measurable_const.sub measurable_id)).pow_const _
        rw [lintegral_add_left h1,
          lintegral_sub_left (fun v => f v ^ (3 : ℝ)),
          lintegral_sub_right (fun v => g v ^ (3 / 2 : ℝ))]

end PlanarDrift.Res
