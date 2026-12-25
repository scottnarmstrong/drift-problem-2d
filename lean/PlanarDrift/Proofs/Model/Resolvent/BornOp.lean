module

public import PlanarDrift.Proofs.Model.Resolvent.Base
public import Mathlib.Analysis.Real.Pi.Bounds

/-! The first series of the resolvent, §5.1, as an operator on bounded functions. The sum
`v = bornOp h` satisfies `v = A q` with a bounded `q = h - η b·∇v`, and it is the only function of
this form. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Res

variable {η Λ : ℝ} {b : Plane → Plane}

theorem pi_div_eight_lt : Real.pi / 8 < 1 / 2 := by linarith [Real.pi_lt_d2]

theorem summable_pi_div_eight : Summable fun n : ℕ => (Real.pi / 8) ^ n :=
  summable_geometric_of_lt_one (by positivity) (by linarith [pi_div_eight_lt])

theorem tsum_pi_div_eight_le : ∑' n : ℕ, (Real.pi / 8) ^ n ≤ 2 := by
  rw [tsum_geometric_of_lt_one (by positivity) (by linarith [pi_div_eight_lt])]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith [pi_div_eight_lt])

/-! ### The sum of the series -/

theorem lintegral_yukawa_rpow_lt_top (hΛ : 0 < Λ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ v, ‖yukawa Λ v‖ₑ ^ p < ∞ := by
  have e : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have := (Kernels.memLp_yukawa hΛ (p := ENNReal.ofReal p)
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp)
    ENNReal.ofReal_ne_top).eLpNorm_lt_top
  rwa [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by rw [Ne, ENNReal.ofReal_eq_zero]; linarith) ENNReal.ofReal_ne_top
    (measurable_yukawa Λ).aestronglyMeasurable, e] at this

theorem lintegral_grad_rpow_lt_top (h : IsBase η Λ b) :
    ∫⁻ v, ENNReal.ofReal (η * ‖∇ (yukawa Λ) v‖) ^ (3 / 2 : ℝ) < ∞ := by
  have e : (ENNReal.ofReal (3 / 2)).toReal = 3 / 2 := ENNReal.toReal_ofReal (by norm_num)
  have := (Kernels.memLp_gradient_yukawa h.pos (p := ENNReal.ofReal (3 / 2))
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
    (by rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))).const_smul η
  have := this.eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) ENNReal.ofReal_ne_top
    ((measurable_gradient_yukawa Λ).const_smul η).aestronglyMeasurable, e] at this
  refine lt_of_eq_of_lt (lintegral_congr fun v => ?_) this
  rw [Pi.smul_apply, ← ofReal_norm, norm_smul, Real.norm_of_nonneg h.eta_nonneg]

theorem exists_bornTerm_succ_le (h : IsBase η Λ b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n x y, |bornTerm η b Λ (n + 1) x y| ≤ M * (Real.pi / 8) ^ n := by
  have h1 := lintegral_yukawa_rpow_lt_top h.pos (p := 3) (by norm_num)
  have h2 := lintegral_grad_rpow_lt_top h
  set M := (∫⁻ v, ‖yukawa Λ v‖ₑ ^ (3 : ℝ)) +
    ∫⁻ v, ENNReal.ofReal (η * ‖∇ (yukawa Λ) v‖) ^ (3 / 2 : ℝ) with hM
  have hMt : M ≠ ∞ := (ENNReal.add_lt_top.2 ⟨h1, h2⟩).ne
  refine ⟨M.toReal, ENNReal.toReal_nonneg, fun n x y => ?_⟩
  have key := bornTerm_succ_weight_le h le_rfl (M := M) (q := ENNReal.ofReal (Real.pi / 8))
    (fun x y => by
      simp only [expWeight_zero, mul_one]
      exact lintegral_mul_le_young (f := fun v => ‖yukawa Λ v‖ₑ)
        (g := fun v => ENNReal.ofReal (η * ‖∇ (yukawa Λ) v‖)) (measurable_yukawa Λ).enorm x y)
    (by simp only [expWeight_zero, mul_one]; exact lintegral_grad_le h) n x y
  rw [expWeight_zero, mul_one, ← ENNReal.ofReal_toReal hMt, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  exact key

theorem summable_bornTerm (h : IsBase η Λ b) (x y : Plane) :
    Summable fun n => bornTerm η b Λ n x y := by
  obtain ⟨M, -, hM⟩ := exists_bornTerm_succ_le h
  rw [← summable_nat_add_iff 1]
  exact (summable_pi_div_eight.mul_left M).of_norm_bounded fun n => hM n x y

/-- The sum of the first series. -/
@[expose] noncomputable def bornKer (η : ℝ) (b : Plane → Plane) (Λ : ℝ) (x y : Plane) : ℝ :=
  ∑' n, bornTerm η b Λ n x y

theorem measurable_bornKer (h : IsBase η Λ b) : Measurable (Function.uncurry (bornKer η b Λ)) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N p => ∑ n ∈ Finset.range N, bornTerm η b Λ n p.1 p.2)
    (fun N => Finset.measurable_fun_sum _ fun n _ =>
      measurable_uncurry_comp (measurable_bornTerm h.meas n) measurable_fst measurable_snd) ?_
  exact tendsto_pi_nhds.2 fun p => (summable_bornTerm h p.1 p.2).hasSum.tendsto_sum_nat

theorem integrable_bornTerm_right (h : IsBase η Λ b) (n : ℕ) (x : Plane) :
    Integrable (fun y => bornTerm η b Λ n x y) ∧
      ∫ y, |bornTerm η b Λ n x y| ≤ Λ⁻¹ * (Real.pi / 8) ^ n := by
  have hm : Measurable fun y => bornTerm η b Λ n x y :=
    measurable_uncurry_comp (measurable_bornTerm h.meas n) measurable_const measurable_id
  have hl := lintegral_bornTerm_right h n x
  have hp := h.pos
  refine ⟨⟨hm.aestronglyMeasurable, hl.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hl

theorem integrable_bornTerm_left (h : IsBase η Λ b) (n : ℕ) (y : Plane) :
    Integrable (fun x => bornTerm η b Λ n x y) ∧
      ∫ x, |bornTerm η b Λ n x y| ≤ Λ⁻¹ * (Real.pi / 8) ^ n := by
  have hm : Measurable fun x => bornTerm η b Λ n x y :=
    measurable_uncurry_comp (measurable_bornTerm h.meas n) measurable_id measurable_const
  have hl := lintegral_bornTerm_left h n y
  have hp := h.pos
  refine ⟨⟨hm.aestronglyMeasurable, hl.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hl

theorem integrable_bornKer (h : IsBase η Λ b) (x : Plane) :
    Integrable (fun y => bornKer η b Λ x y) := by
  have hm : Measurable fun y => bornKer η b Λ x y :=
    measurable_uncurry_comp (measurable_bornKer h) measurable_const measurable_id
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hp := h.pos
  calc ∫⁻ y, ‖bornKer η b Λ x y‖ₑ ≤ ∫⁻ y, ∑' n, ‖bornTerm η b Λ n x y‖ₑ :=
        lintegral_mono fun y => enorm_tsum_le_tsum_enorm
    _ = ∑' n, ∫⁻ y, ‖bornTerm η b Λ n x y‖ₑ := lintegral_tsum fun n =>
        (measurable_uncurry_comp (measurable_bornTerm h.meas n) measurable_const
          measurable_id).enorm.aemeasurable
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Λ⁻¹ * (Real.pi / 8) ^ n) :=
        ENNReal.tsum_le_tsum fun n => lintegral_bornTerm_right h n x
    _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (summable_pi_div_eight.mul_left _)]
        exact ENNReal.ofReal_lt_top

/-! ### Convolutions with the kernel without a drift -/

/-- `A h`. -/
@[expose] noncomputable def conv (Λ : ℝ) (h : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y, yukawa Λ (x - y) * h y

/-- `∇A h`. -/
@[expose] noncomputable def gconv (Λ : ℝ) (h : Plane → ℝ) (x : Plane) : Plane :=
  ∫ y, h y • ∇ (yukawa Λ) (x - y)

/-- `-η b·∇A h`. -/
@[expose] noncomputable def stepOp (η : ℝ) (b : Plane → Plane) (Λ : ℝ) (h : Plane → ℝ)
    (z : Plane) : ℝ :=
  -(η * ⟪b z, gconv Λ h z⟫)

/-- A bounded measurable function. -/
structure IsBdd (H : ℝ) (h : Plane → ℝ) : Prop where
  meas : Measurable h
  le : ∀ x, |h x| ≤ H

variable {H H' : ℝ} {h h' : Plane → ℝ}

theorem IsBdd.nonneg (hh : IsBdd H h) : 0 ≤ H := (abs_nonneg _).trans (hh.le 0)

theorem IsBdd.add (hh : IsBdd H h) (hh' : IsBdd H' h') : IsBdd (H + H') (fun x => h x + h' x) :=
  ⟨hh.meas.add hh'.meas, fun x => (abs_add_le _ _).trans (add_le_add (hh.le x) (hh'.le x))⟩

theorem IsBdd.sub (hh : IsBdd H h) (hh' : IsBdd H' h') : IsBdd (H + H') (fun x => h x - h' x) :=
  ⟨hh.meas.sub hh'.meas, fun x => (abs_sub _ _).trans (add_le_add (hh.le x) (hh'.le x))⟩

theorem IsBdd.const_mul (hh : IsBdd H h) (a : ℝ) : IsBdd (|a| * H) (fun x => a * h x) :=
  ⟨hh.meas.const_mul a, fun x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh.le x) (abs_nonneg a)⟩

theorem gradient_conv (hΛ : 0 < Λ) (hh : IsBdd H h) : ∇ (conv Λ h) = gconv Λ h :=
  funext (Kernels.gradient_yukawa_conv hΛ hh.meas.aestronglyMeasurable (.of_forall hh.le))

theorem contDiff_conv (hΛ : 0 < Λ) (hh : IsBdd H h) : ContDiff ℝ 1 (conv Λ h) :=
  Kernels.contDiff_yukawa_conv hΛ hh.meas.aestronglyMeasurable (.of_forall hh.le)

theorem abs_conv_le (hΛ : 0 < Λ) (hh : IsBdd H h) (x : Plane) : |conv Λ h x| ≤ H / Λ :=
  Kernels.abs_yukawa_conv_le hΛ hh.meas.aestronglyMeasurable (.of_forall hh.le) x

theorem continuous_gconv (hΛ : 0 < Λ) (hh : IsBdd H h) : Continuous (gconv Λ h) := by
  rw [← gradient_conv hΛ hh]
  exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    ((contDiff_conv hΛ hh).continuous_fderiv one_ne_zero)

theorem gconv_facts (hΛ : 0 < Λ) (hh : IsBdd H h) (x : Plane) :
    Integrable (fun y => h y • ∇ (yukawa Λ) (x - y)) ∧
      ‖gconv Λ h x‖ ≤ H * ∫ v, ‖∇ (yukawa Λ) v‖ := by
  have := (Kernels.conv_bounded (ContinuousLinearMap.lsmul ℝ ℝ).flip
    (fun k e => by simp [norm_smul, mul_comm]) (Kernels.integrable_gradient_yukawa hΛ)
    hh.meas.aestronglyMeasurable (.of_forall hh.le)).2 x
  exact this

theorem norm_gconv_le (hΛ : 0 < Λ) (hh : IsBdd H h) (x : Plane) :
    ‖gconv Λ h x‖ ≤ H * (Real.pi / 2 / √Λ) :=
  (gconv_facts hΛ hh x).2.trans
    (mul_le_mul_of_nonneg_left (Kernels.integral_norm_gradient_yukawa_le hΛ) hh.nonneg)

theorem gconv_sub (hΛ : 0 < Λ) (hh : IsBdd H h) (hh' : IsBdd H' h') (x : Plane) :
    gconv Λ (fun y => h y - h' y) x = gconv Λ h x - gconv Λ h' x := by
  simp only [gconv, sub_smul]
  exact integral_sub (gconv_facts hΛ hh x).1 (gconv_facts hΛ hh' x).1

theorem IsBase.isBdd_stepOp (hB : IsBase η Λ b) (hh : IsBdd H h) :
    IsBdd (H * (Real.pi / 8)) (stepOp η b Λ h) := by
  refine ⟨((hB.meas.inner (continuous_gconv hB.pos hh).measurable).const_mul η).neg, fun x => ?_⟩
  have hs : 0 < √Λ := Real.sqrt_pos.2 hB.pos
  have h0 := hB.eta_nonneg
  rw [stepOp, abs_neg, abs_mul, abs_of_nonneg h0]
  calc η * |⟪b x, gconv Λ h x⟫| ≤ √Λ / 4 * (1 * (H * (Real.pi / 2 / √Λ))) := by
        gcongr
        · exact hB.eta_le
        · refine (abs_real_inner_le_norm _ _).trans ?_
          gcongr
          · exact hB.norm_le x
          · exact norm_gconv_le hB.pos hh x
    _ = _ := by field_simp; ring

theorem IsBase.iterate (hB : IsBase η Λ b) (hh : IsBdd H h) (n : ℕ) :
    IsBdd (H * (Real.pi / 8) ^ n) ((stepOp η b Λ)^[n] h) := by
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    exact hB.isBdd_stepOp ih

/-! ### The terms of the series as operators -/

theorem integral_stepKer (hΛ : 0 < Λ) (hh : IsBdd H h) (z : Plane) :
    ∫ y, stepKer η b Λ z y * h y = -stepOp η b Λ h z := by
  rw [stepOp, neg_neg, gconv, ← integral_inner (gconv_facts hΛ hh z).1, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [stepKer, inner_smul_right]
  ring

theorem integral_bornTerm (hB : IsBase η Λ b) (n : ℕ) (hh : IsBdd H h) (x : Plane) :
    ∫ y, bornTerm η b Λ n x y * h y = conv Λ ((stepOp η b Λ)^[n] h) x := by
  induction n generalizing h H with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih (hB.isBdd_stepOp hh)]
    have hm1 : Measurable fun p : Plane × Plane => bornTerm η b Λ n x p.2 :=
      measurable_uncurry_comp (measurable_bornTerm hB.meas n) measurable_const measurable_snd
    have hm2 : Measurable fun p : Plane × Plane => stepKer η b Λ p.2 p.1 :=
      measurable_uncurry_comp (measurable_stepKer hB.meas) measurable_snd measurable_fst
    have hi : Integrable (Function.uncurry fun y z =>
        bornTerm η b Λ n x z * stepKer η b Λ z y * h y) (volume.prod volume) := by
      have hm : Measurable (Function.uncurry fun y z =>
          bornTerm η b Λ n x z * stepKer η b Λ z y * h y) :=
        (hm1.mul hm2).mul (hh.meas.comp measurable_fst)
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm _ hm.enorm.aemeasurable]
      calc _ ≤ ∫⁻ z, ∫⁻ y, ‖bornTerm η b Λ n x z‖ₑ * ENNReal.ofReal H * ‖stepKer η b Λ z y‖ₑ := by
            refine lintegral_mono fun z => lintegral_mono fun y => ?_
            simp only [Function.uncurry, enorm_mul]
            rw [mul_right_comm]
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hh.le y)
        _ ≤ ∫⁻ z, ‖bornTerm η b Λ n x z‖ₑ * (ENNReal.ofReal H * ENNReal.ofReal (Real.pi / 8)) := by
            refine lintegral_mono fun z => ?_
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top),
              mul_assoc]
            gcongr
            exact lintegral_stepKer_right hB z
        _ < ∞ := by
            rw [lintegral_mul_const' _ _
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
            exact ENNReal.mul_lt_top ((lintegral_bornTerm_right hB n x).trans_lt
              ENNReal.ofReal_lt_top) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                ENNReal.ofReal_lt_top)
    have e1 : ∀ y, bornTerm η b Λ (n + 1) x y * h y =
        -∫ z, bornTerm η b Λ n x z * stepKer η b Λ z y * h y := fun y => by
      rw [bornTerm_succ, neg_mul, integral_mul_const]
    simp_rw [e1]
    rw [integral_neg, integral_integral_swap hi, ← integral_neg]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [mul_assoc, integral_const_mul]
    rw [integral_stepKer hB.pos hh, mul_neg, neg_neg]

/-- `(Λ+𝓛)⁻¹h` for a bounded function `h`. -/
@[expose] noncomputable def bornOp (η : ℝ) (b : Plane → Plane) (Λ : ℝ) (h : Plane → ℝ)
    (x : Plane) : ℝ :=
  ∫ y, bornKer η b Λ x y * h y

/-- `h - η b·∇(bornOp h)`. -/
@[expose] noncomputable def source (η : ℝ) (b : Plane → Plane) (Λ : ℝ) (h : Plane → ℝ)
    (y : Plane) : ℝ :=
  ∑' n, (stepOp η b Λ)^[n] h y

theorem summable_iterate (hB : IsBase η Λ b) (hh : IsBdd H h) (y : Plane) :
    Summable fun n => (stepOp η b Λ)^[n] h y :=
  (summable_pi_div_eight.mul_left H).of_norm_bounded fun n => (hB.iterate hh n).le y

theorem isBdd_source (hB : IsBase η Λ b) (hh : IsBdd H h) : IsBdd (2 * H) (source η b Λ h) := by
  constructor
  · refine measurable_of_tendsto_metrizable
      (f := fun N y => ∑ n ∈ Finset.range N, (stepOp η b Λ)^[n] h y)
      (fun N => Finset.measurable_fun_sum _ fun n _ => (hB.iterate hh n).meas) ?_
    exact tendsto_pi_nhds.2 fun y => (summable_iterate hB hh y).hasSum.tendsto_sum_nat
  · intro y
    have h1 := tsum_of_norm_bounded (f := fun n => (stepOp η b Λ)^[n] h y)
      (summable_pi_div_eight.mul_left H).hasSum fun n => (hB.iterate hh n).le y
    refine h1.trans ?_
    rw [tsum_mul_left, mul_comm]
    exact mul_le_mul_of_nonneg_right tsum_pi_div_eight_le hh.nonneg

/-- Integration of the series against an integrable kernel. -/
theorem hasSum_source {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hB : IsBase η Λ b) (hh : IsBdd H h) {k : Plane → E} (hk : Integrable k) :
    HasSum (fun n => ∫ y, (stepOp η b Λ)^[n] h y • k y) (∫ y, source η b Λ h y • k y) := by
  have hi : ∀ n, Integrable fun y => (stepOp η b Λ)^[n] h y • k y := fun n =>
    hk.bdd_smul (H * (Real.pi / 8) ^ n) (hB.iterate hh n).meas.aestronglyMeasurable
      (.of_forall (hB.iterate hh n).le)
  have := hasSum_integral_of_summable_integral_norm hi ?_
  · simp only [source, ← (summable_iterate hB hh _).tsum_smul_const]
    exact this
  · refine ((summable_pi_div_eight.mul_left H).mul_right (∫ y, ‖k y‖)).of_nonneg_of_le
      (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
    rw [← integral_const_mul]
    refine integral_mono (hi n).norm (hk.norm.const_mul _) fun y => ?_
    simp only [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hB.iterate hh n).le y) (norm_nonneg _)

theorem hasSum_bornOp (hB : IsBase η Λ b) (hh : IsBdd H h) (x : Plane) :
    HasSum (fun n => conv Λ ((stepOp η b Λ)^[n] h) x) (bornOp η b Λ h x) := by
  have hi : ∀ n, Integrable fun y => bornTerm η b Λ n x y * h y := fun n =>
    (integrable_bornTerm_right hB n x).1.mul_bdd (c := H) hh.meas.aestronglyMeasurable
      (.of_forall hh.le)
  have hs : Summable fun n => ∫ y, ‖bornTerm η b Λ n x y * h y‖ := by
    refine ((summable_pi_div_eight.mul_left Λ⁻¹).mul_right H).of_nonneg_of_le
      (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (integrable_bornTerm_right hB n x).2 hh.nonneg)
    rw [← integral_mul_const]
    refine integral_mono (hi n).norm ((integrable_bornTerm_right hB n x).1.abs.mul_const H)
      fun y => ?_
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hh.le y) (abs_nonneg _)
  have := hasSum_integral_of_summable_integral_norm hi hs
  simp only [integral_bornTerm hB _ hh, tsum_mul_right] at this
  exact this

theorem bornOp_eq (hB : IsBase η Λ b) (hh : IsBdd H h) :
    bornOp η b Λ h = conv Λ (source η b Λ h) := by
  funext x
  have h1 := hasSum_source hB hh
    ((Kernels.integrable_yukawa hB.pos).comp_sub_left x)
  simp only [smul_eq_mul, mul_comm _ (yukawa Λ _)] at h1
  exact (hasSum_bornOp hB hh x).unique h1

theorem source_eq (hB : IsBase η Λ b) (hh : IsBdd H h) (z : Plane) :
    source η b Λ h z = h z + stepOp η b Λ (source η b Λ h) z := by
  have h1 := hasSum_source hB hh
    ((Kernels.integrable_gradient_yukawa hB.pos).comp_sub_left z)
  have h2 := ((h1.mapL (innerSL ℝ (b z))).mul_left η).neg
  have h3 : HasSum (fun n => (stepOp η b Λ)^[n + 1] h z)
      (stepOp η b Λ (source η b Λ h) z) := by
    refine h2.congr_fun fun n => ?_
    rw [Function.iterate_succ_apply']
    rfl
  exact ((summable_iterate hB hh z).tsum_eq_zero_add).trans (by rw [h3.tsum_eq]; rfl)

/-- Uniqueness: `A q` with `q = h - η b·∇A q` is `bornOp h`. -/
theorem conv_eq_bornOp (hB : IsBase η Λ b) (hh : IsBdd H h) {q : Plane → ℝ} {Q : ℝ}
    (hq : IsBdd Q q) (e : ∀ z, q z = h z + stepOp η b Λ q z) :
    conv Λ q = bornOp η b Λ h := by
  have hs := isBdd_source hB hh
  have hd := hq.sub hs
  have key : ∀ n : ℕ, IsBdd ((Q + 2 * H) * (Real.pi / 8) ^ n)
      (fun x => q x - source η b Λ h x) := by
    intro n
    induction n with
    | zero => simpa using hd
    | succ n ih =>
      have h1 := hB.isBdd_stepOp ih
      rw [pow_succ, ← mul_assoc]
      convert h1 using 2 with z
      rw [e z, source_eq hB hh z]
      simp only [stepOp, gconv_sub hB.pos hq hs, inner_sub_right]
      ring
  have h0 : ∀ x, q x = source η b Λ h x := fun x => by
    have ht : Tendsto (fun n : ℕ => (Q + 2 * H) * (Real.pi / 8) ^ n) atTop (𝓝 0) := by
      simpa using summable_pi_div_eight.tendsto_atTop_zero.const_mul (Q + 2 * H)
    have := ge_of_tendsto' ht fun n => (key n).le x
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  rw [bornOp_eq hB hh, funext h0]

end PlanarDrift.Res
