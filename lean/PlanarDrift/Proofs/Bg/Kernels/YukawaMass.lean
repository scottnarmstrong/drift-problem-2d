module

public import PlanarDrift.Proofs.Bg.Kernels.YukawaBasic
public import Mathlib.MeasureTheory.Function.L2Space
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! `Bg.YukawaMass` (§7.6): the dependence of the kernel of `(θ-Δ)⁻¹` on `θ`. The convolution
of two kernels is an integral over two times; by the semigroup property and Tonelli's theorem it is
an integral over their sum. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Kernels

/-! ### The convolution of two kernels -/

theorem ofReal_yukawa {θ : ℝ} (hθ : 0 < θ) {x : Plane} (hx : x ≠ 0) :
    ENNReal.ofReal (yukawa θ x) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(θ * t)) * heat t x) :=
  ofReal_integral_eq_lintegral_ofReal (integrableOn_yukawa hθ hx)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht =>
      mul_nonneg (Real.exp_pos _).le (heat_nonneg ht x))

theorem lintegral_heat_mul_heat {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Plane) :
    ∫⁻ y, ENNReal.ofReal (heat s (x - y) * heat t y) = ENNReal.ofReal (heat (s + t) x) := by
  have h := integral_heat_mul_heat hs ht x
  rw [← h, ofReal_integral_eq_lintegral_ofReal]
  · refine Integrable.of_integral_ne_zero ?_
    rw [h]; exact (heat_pos (by positivity) x).ne'
  · exact .of_forall fun y => mul_nonneg (heat_nonneg hs _) (heat_nonneg ht _)

/-- The change of the variables from two times to one time and the sum. -/
theorem lintegral_sum_times {f : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), f t (s + t) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioo 0 u, f t u := by
  have h1 : ∀ t, ∫⁻ s in Ioi (0 : ℝ), f t (s + t) = ∫⁻ u, (Ioi t).indicator (f t) u := by
    intro t
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_add_right_eq_self
      (fun u => (Ioi t).indicator (f t) u) t]
    refine lintegral_congr fun s => ?_
    simp [indicator]
  simp_rw [h1]
  let g : ℝ → ℝ → ℝ≥0∞ := fun t u => {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}.indicator
    (Function.uncurry f) (t, u)
  have hs : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hg : Measurable (Function.uncurry g) := hf.indicator hs
  calc _ = ∫⁻ t, ∫⁻ u, g t u := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun t => ?_
        by_cases ht : 0 < t <;> simp [indicator, g, ht]
    _ = ∫⁻ u, ∫⁻ t, g t u := lintegral_lintegral_swap hg.aemeasurable
    _ = _ := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun u => ?_
        by_cases hu : 0 < u
        · rw [indicator_of_mem (mem_Ioi.2 hu), ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun t => ?_
          simp [indicator, g]
        · rw [indicator_of_notMem (by simpa using hu)]
          refine (lintegral_congr fun t => ?_).trans lintegral_zero
          refine indicator_of_notMem ?_ _
          rintro ⟨h2, h3⟩
          exact hu (h2.trans h3)

theorem lintegral_yukawa_mul_yukawa {θ θ' : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ') (x : Plane) :
    ∫⁻ y, ENNReal.ofReal (yukawa θ (x - y) * yukawa θ' y) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioo 0 u,
        ENNReal.ofReal (Real.exp (-(θ * (u - t))) * Real.exp (-(θ' * t)) * heat u x) := by
  have hmh : Measurable fun p : ℝ × Plane => heat p.1 p.2 := measurable_heat
  have hq := ((volume : Measure Plane).measurePreserving_sub_left x).quasiMeasurePreserving
  have m1 : ∀ y, Measurable fun s => ENNReal.ofReal (Real.exp (-(θ * s)) * heat s (x - y)) :=
    fun y => ((by fun_prop : Measurable fun s : ℝ => Real.exp (-(θ * s))).mul
      (hmh.comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
  have m2 : Measurable fun q : (Plane × ℝ) × ℝ =>
      ENNReal.ofReal (Real.exp (-(θ * q.2)) * heat q.2 (x - q.1.1)) *
        ENNReal.ofReal (Real.exp (-(θ' * q.1.2)) * heat q.1.2 q.1.1) := by
    refine Measurable.mul (Measurable.ennreal_ofReal (Measurable.mul (by fun_prop) ?_))
      (Measurable.ennreal_ofReal (Measurable.mul (by fun_prop) ?_))
    · exact hmh.comp (measurable_snd.prodMk (measurable_const.sub measurable_fst.fst))
    · exact hmh.comp (measurable_fst.snd.prodMk measurable_fst.fst)
  have e1 : ∀ᵐ y : Plane, ENNReal.ofReal (yukawa θ (x - y) * yukawa θ' y) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(θ * s)) * heat s (x - y)) *
          ENNReal.ofReal (Real.exp (-(θ' * t)) * heat t y) := by
    filter_upwards [ae_ne_zero, hq.ae ae_ne_zero] with y hy hxy
    rw [ENNReal.ofReal_mul (yukawa_nonneg _ _), ofReal_yukawa hθ hxy, ofReal_yukawa hθ' hy]
    simp_rw [lintegral_mul_const _ (m1 y)]
    rw [lintegral_const_mul]
    exact ((by fun_prop : Measurable fun s : ℝ => Real.exp (-(θ' * s))).mul
      (hmh.comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
  rw [lintegral_congr_ae e1, lintegral_lintegral_swap]
  swap
  · exact (Measurable.lintegral_prod_right' m2).aemeasurable
  have e2 : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ y : Plane, ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(θ * s)) * heat s (x - y)) *
          ENNReal.ofReal (Real.exp (-(θ' * t)) * heat t y) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
        (Real.exp (-(θ * (s + t - t))) * Real.exp (-(θ' * t)) * heat (s + t) x) := by
    intro t (ht : 0 < t)
    rw [lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
      rw [add_sub_cancel_right, ENNReal.ofReal_mul (by positivity),
        ← lintegral_heat_mul_heat hs ht x, ← lintegral_const_mul]
      · refine lintegral_congr fun y => ?_
        have := heat_nonneg hs (x - y)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      · exact (((continuous_heat s).comp (by fun_prop)).mul
          (continuous_heat t)).measurable.ennreal_ofReal
    · exact (m2.comp ((measurable_fst.prodMk measurable_const).prodMk
        measurable_snd)).aemeasurable
  rw [setLIntegral_congr_fun measurableSet_Ioi e2]
  refine lintegral_sum_times
    (f := fun t u =>
      ENNReal.ofReal (Real.exp (-(θ * (u - t))) * Real.exp (-(θ' * t)) * heat u x)) ?_
  exact (Measurable.mul (by fun_prop)
    (hmh.comp (measurable_snd.prodMk measurable_const))).ennreal_ofReal

/-- The convolution of the kernels, as an integral over one time. -/
theorem integral_yukawa_mul_yukawa {θ θ' : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ') (x : Plane) :
    ∫ y, yukawa θ (x - y) * yukawa θ' y = ∫ u in Ioi (0 : ℝ),
      (∫ t in Ioo 0 u, Real.exp (-(θ * (u - t))) * Real.exp (-(θ' * t))) * heat u x := by
  have hm : Measurable fun p : ℝ × ℝ =>
      Real.exp (-(θ * (p.1 - p.2))) * Real.exp (-(θ' * p.2)) * heat p.1 x :=
    Measurable.mul (by fun_prop) (measurable_heat.comp (measurable_fst.prodMk measurable_const))
  have e : (fun u => (∫ t in Ioo 0 u, Real.exp (-(θ * (u - t))) * Real.exp (-(θ' * t))) *
      heat u x) = fun u => ∫ t in Ioo 0 u,
        Real.exp (-(θ * (u - t))) * Real.exp (-(θ' * t)) * heat u x := by
    funext u; rw [integral_mul_const]
  have hJ : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ ∫ t in Ioo 0 u,
      Real.exp (-(θ * (u - t))) * Real.exp (-(θ' * t)) * heat u x := fun u hu =>
    integral_nonneg fun t => mul_nonneg (by positivity) (heat_nonneg hu x)
  have hmJ : AEStronglyMeasurable (fun u => ∫ t in Ioo 0 u,
      Real.exp (-(θ * (u - t))) * Real.exp (-(θ' * t)) * heat u x) (volume.restrict (Ioi 0)) := by
    have h2 : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    have h3 := ((hm.indicator h2).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))).aestronglyMeasurable (μ := volume.restrict (Ioi 0))
    refine h3.congr (.of_forall fun u => ?_)
    dsimp only
    rw [← integral_indicator measurableSet_Ioo]
    rfl
  rw [e, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun y => mul_nonneg (yukawa_nonneg _ _) (yukawa_nonneg _ _))
    (((integrable_yukawa hθ).comp_sub_left x).aestronglyMeasurable.mul
      (integrable_yukawa hθ').aestronglyMeasurable),
    integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono hJ) hmJ,
    lintegral_yukawa_mul_yukawa hθ hθ']
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  refine (ofReal_integral_eq_lintegral_ofReal ?_
    (.of_forall fun t => mul_nonneg (by positivity) (heat_nonneg hu x))).symm
  exact ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(θ * (u - t))) *
    Real.exp (-(θ' * t)) * heat u x).integrableOn_Icc (a := 0) (b := u)).mono_set
      Ioo_subset_Icc_self

theorem sub_mul_integral_exp (θ θ' : ℝ) {u : ℝ} (hu : 0 < u) :
    (θ' - θ) * ∫ t in Ioo 0 u, Real.exp (-(θ * (u - t))) * Real.exp (-(θ' * t)) =
      Real.exp (-(θ * u)) - Real.exp (-(θ' * u)) := by
  rw [← integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -(Real.exp (-(θ * (u - t))) * Real.exp (-(θ' * t))))]
  · simp; ring
  · intro t _
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(θ * (u - t))))
        (Real.exp (-(θ * (u - t))) * θ) t := by
      simpa using (((hasDerivAt_id t).const_sub u).const_mul θ).neg.exp
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(θ' * t))) (Real.exp (-(θ' * t)) * -θ') t := by
      simpa using ((hasDerivAt_id t).const_mul θ').neg.exp
    refine (h1.mul h2).neg.congr_deriv ?_
    ring
  · exact (by fun_prop : Continuous fun t : ℝ => (θ' - θ) * (Real.exp (-(θ * (u - t))) *
      Real.exp (-(θ' * t)))).intervalIntegrable _ _

theorem integrable_yukawa_mul_yukawa {θ θ' : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ') (x : Plane) :
    Integrable (fun y => yukawa θ (x - y) * yukawa θ' y) :=
  MemLp.integrable_mul
    ((memLp_yukawa hθ (p := 2) (by norm_num) (by norm_num)).comp_measurePreserving
    ((volume : Measure Plane).measurePreserving_sub_left x))
    (memLp_yukawa hθ' (p := 2) (by norm_num) (by norm_num))

theorem yukawa_sub_yukawa {θ θ' : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ') {x : Plane} (hx : x ≠ 0) :
    yukawa θ x - yukawa θ' x = (θ' - θ) * ∫ y, yukawa θ (x - y) * yukawa θ' y := by
  rw [integral_yukawa_mul_yukawa hθ hθ', ← integral_const_mul]
  unfold yukawa
  rw [← integral_sub (integrableOn_yukawa hθ hx) (integrableOn_yukawa hθ' hx)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [← mul_assoc, sub_mul_integral_exp θ θ' hu, sub_mul]

theorem integral_yukawa_sq {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, yukawa θ x ^ 2 = (4 * Real.pi * θ)⁻¹ := by
  have h := integral_yukawa_mul_yukawa hθ hθ 0
  simp only [zero_sub, yukawa_neg, ← pow_two] at h
  rw [h, mul_inv, ← integral_exp_neg_mul_Ioi hθ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
  have e : ∀ t : ℝ, Real.exp (-(θ * (u - t))) * Real.exp (-(θ * t)) = Real.exp (-(θ * u)) := by
    intro t; rw [← Real.exp_add]; congr 1; ring
  simp only [e, setIntegral_const, heat]
  simp [hu.le]
  field_simp

/-! ### The derivative in `θ` -/

theorem hasDerivAt_gradient_yukawa {θ : ℝ} (hθ : 0 < θ) {x : Plane} (hx : x ≠ 0) :
    HasDerivAt (fun s => ∇ (yukawa s) x) ((yukawa θ x / 2) • x) θ := by
  have hθ2 : 0 < θ / 2 := by positivity
  have hF : ∀ s ∈ Ioi (0 : ℝ), ∇ (yukawa s) x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) • ∇ (heat t) x :=
    fun s hs => (gradient_yukawa hs hx).2
  have e : (yukawa θ x / 2) • x =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-(θ * t)) * heat t x / 2) • x := by
    rw [integral_smul_const, integral_div]; rfl
  rw [e]
  refine HasDerivAt.congr_of_eventuallyEq ?_ (eventually_of_mem (Ioi_mem_nhds hθ) hF)
  have hm : ∀ s, AEStronglyMeasurable (fun t => Real.exp (-(s * t)) • ∇ (heat t) x)
      (volume.restrict (Ioi 0)) := fun s =>
    ((by fun_prop : Measurable fun t : ℝ => Real.exp (-(s * t))).smul
      (measurable_gradient_heat.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi (θ / 2))
    (F := fun s t => Real.exp (-(s * t)) • ∇ (heat t) x)
    (F' := fun s t => (Real.exp (-(s * t)) * heat t x / 2) • x)
    (bound := fun t => Real.exp (-(θ / 2 * t)) * heat t x / 2 * ‖x‖)
    (Ioi_mem_nhds (by linarith)) (.of_forall hm) (gradient_yukawa hθ hx).1
    (((integrableOn_yukawa hθ hx).div_const 2).smul_const x).aestronglyMeasurable ?_
    (((integrableOn_yukawa hθ2 hx).div_const 2).mul_const _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have h0 := heat_nonneg ht x
    have ht' : 0 < t := ht
    have hs' : θ / 2 < s := hs
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht' : t ≠ 0 := (mem_Ioi.1 ht).ne'
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(s * t))) (Real.exp (-(s * t)) * -t) s := by
      simpa using ((hasDerivAt_id s).mul_const t).neg.exp
    refine (h1.smul_const (∇ (heat t) x)).congr_deriv ?_
    rw [gradient_heat, smul_smul]
    congr 1
    field_simp

/-! ### The differences -/

theorem abs_exp_sub_exp_le {θ θ' t : ℝ} (h : θ ≤ θ') (ht : 0 < t) :
    |Real.exp (-(θ * t)) - Real.exp (-(θ' * t))| ≤ (θ' - θ) * (t * Real.exp (-(θ * t))) := by
  have h1 : Real.exp (-(θ' * t)) ≤ Real.exp (-(θ * t)) :=
    Real.exp_le_exp.2 (neg_le_neg (by gcongr))
  have h2 : Real.exp (-(θ' * t)) = Real.exp (-(θ * t)) * Real.exp (-((θ' - θ) * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.add_one_le_exp (-((θ' - θ) * t))
  rw [abs_of_nonneg (sub_nonneg.2 h1), h2]
  nlinarith [Real.exp_pos (-(θ * t))]

/-- The derivatives of the difference are bounded by any integrable bound for the integrand. -/
theorem norm_iteratedFDeriv_sub_le {θ θ' : ℝ} (hθ : 0 < θ) (h : θ ≤ θ') {x : Plane} (hx : x ≠ 0)
    (n : ℕ) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hb : ∀ t : ℝ, 0 < t → t * Real.exp (-(θ * t)) * ‖iteratedFDeriv ℝ n (heat t) x‖ ≤ g t) :
    ‖iteratedFDeriv ℝ n (fun y => yukawa θ y - yukawa θ' y) x‖ ≤
      (θ' - θ) * ∫ t in Ioi (0 : ℝ), g t := by
  have hθ' := hθ.trans_le h
  have hc : ∀ {s : ℝ}, 0 < s → ContDiffAt ℝ n (yukawa s) x := fun hs =>
    ((contDiffOn_yukawa hs).contDiffAt (isOpen_compl_zero.mem_nhds hx)).of_le
      (by exact_mod_cast le_top)
  have e : iteratedFDeriv ℝ n (fun y => yukawa θ y - yukawa θ' y) x =
      iteratedFDeriv ℝ n (yukawa θ) x - iteratedFDeriv ℝ n (yukawa θ') x :=
    iteratedFDeriv_sub_apply (hc hθ) (hc hθ')
  obtain ⟨i1, e1⟩ := iteratedFDeriv_yukawa hθ n hx
  obtain ⟨i2, e2⟩ := iteratedFDeriv_yukawa hθ' n hx
  rw [e, e1, e2, ← integral_sub i1 i2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  calc _ ≤ (θ' - θ) * (t * Real.exp (-(θ * t))) * ‖iteratedFDeriv ℝ n (heat t) x‖ := by
        gcongr; exact abs_exp_sub_exp_le h ht
    _ = (θ' - θ) * (t * Real.exp (-(θ * t)) * ‖iteratedFDeriv ℝ n (heat t) x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb t ht) (sub_nonneg.2 h)

theorem exists_difference_one : ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ θ' : ℝ) (x : Plane), 0 < θ → θ ≤ θ' →
    x ≠ 0 → ‖iteratedFDeriv ℝ 1 (fun y => yukawa θ y - yukawa θ' y) x‖ ≤
      C * (θ' - θ) * ‖x‖ ^ 2 / ‖x‖ ^ 1 * (1 + Real.posLog (√θ * ‖x‖)⁻¹) *
        Real.exp (-(√θ * ‖x‖ / 2)) := by
  have hp := Real.pi_pos
  refine ⟨(4 * Real.pi)⁻¹ * 28 / 2, by positivity, fun θ θ' x hθ h hx => ?_⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine (norm_iteratedFDeriv_sub_le hθ h hx 1
    (g := fun t => ‖x‖ / 2 * (Real.exp (-(θ * t)) * heat t x))
    ((integrableOn_yukawa hθ hx).const_mul _) fun t ht => ?_).trans ?_
  · rw [← Basic.norm_gradient_eq_iteratedFDeriv, norm_gradient_heat ht]
    exact le_of_eq (by field_simp)
  · rw [integral_const_mul]
    have h1 : θ' - θ ≥ 0 := sub_nonneg.2 h
    calc _ ≤ (θ' - θ) * (‖x‖ / 2 * ((4 * Real.pi)⁻¹ * 28 * (1 + Real.posLog (√θ * ‖x‖)⁻¹) *
          Real.exp (-(√θ * ‖x‖ / 2)))) := by
          gcongr; exact yukawa_le hθ hx
      _ = _ := by field_simp

theorem exists_difference_two : ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ θ' : ℝ) (x : Plane), 0 < θ → θ ≤ θ' →
    x ≠ 0 → ‖iteratedFDeriv ℝ 2 (fun y => yukawa θ y - yukawa θ' y) x‖ ≤
      C * (θ' - θ) * ‖x‖ ^ 2 / ‖x‖ ^ 2 * (1 + Real.posLog (√θ * ‖x‖)⁻¹) *
        Real.exp (-(√θ * ‖x‖ / 2)) := by
  obtain ⟨C, hC, hb⟩ := exists_iteratedFDeriv_heat_le 2
  refine ⟨C * 28, by positivity, fun θ θ' x hθ h hx => ?_⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨i1, i2⟩ := integral_log_le hθ hx0
  refine (norm_iteratedFDeriv_sub_le hθ h hx 2 (i1.const_mul C) fun t ht => ?_).trans ?_
  · have h2 : t * t ^ (-(1 + ((2 : ℕ) : ℝ) / 2)) = t⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_one_add' ht.le (by norm_num)]; norm_num
    calc _ ≤ t * Real.exp (-(θ * t)) * (C * t ^ (-(1 + ((2 : ℕ) : ℝ) / 2)) *
          Real.exp (-(‖x‖ ^ 2 / (8 * t)))) := by gcongr; exact hb t x ht
      _ = C * (Real.exp (-(θ * t)) * ((t * t ^ (-(1 + ((2 : ℕ) : ℝ) / 2))) *
          Real.exp (-(‖x‖ ^ 2 / (8 * t))))) := by ring
      _ = _ := by rw [h2]
  · rw [integral_const_mul]
    have h1 : θ' - θ ≥ 0 := sub_nonneg.2 h
    calc _ ≤ (θ' - θ) * (C * (28 * (1 + Real.posLog (√θ * ‖x‖)⁻¹) *
          Real.exp (-(√θ * ‖x‖ / 2)))) := by gcongr
      _ = _ := by field_simp

theorem exists_difference_three : ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ θ' : ℝ) (x : Plane), 0 < θ → θ ≤ θ' →
    x ≠ 0 → ‖iteratedFDeriv ℝ 3 (fun y => yukawa θ y - yukawa θ' y) x‖ ≤
      C * (θ' - θ) * ‖x‖ ^ 2 / ‖x‖ ^ 3 * (1 + Real.posLog (√θ * ‖x‖)⁻¹) *
        Real.exp (-(√θ * ‖x‖ / 2)) := by
  obtain ⟨C, hC, hb⟩ := exists_iteratedFDeriv_heat_le 3
  obtain ⟨A, hA, hA'⟩ := exists_integral_power_le (p := 3 / 2) (by norm_num)
  refine ⟨C * A, by positivity, fun θ θ' x hθ h hx => ?_⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨i1, i2⟩ := hA' θ ‖x‖ hθ hx0
  refine (norm_iteratedFDeriv_sub_le hθ h hx 3 (i1.const_mul C) fun t ht => ?_).trans ?_
  · have h2 : t * t ^ (-(1 + ((3 : ℕ) : ℝ) / 2)) = t ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_one_add' ht.le (by norm_num)]; norm_num
    calc _ ≤ t * Real.exp (-(θ * t)) * (C * t ^ (-(1 + ((3 : ℕ) : ℝ) / 2)) *
          Real.exp (-(‖x‖ ^ 2 / (8 * t)))) := by gcongr; exact hb t x ht
      _ = C * (Real.exp (-(θ * t)) * ((t * t ^ (-(1 + ((3 : ℕ) : ℝ) / 2))) *
          Real.exp (-(‖x‖ ^ 2 / (8 * t))))) := by ring
      _ = _ := by rw [h2]
  · rw [integral_const_mul]
    have h1 : θ' - θ ≥ 0 := sub_nonneg.2 h
    have h3 : ‖x‖ ^ (2 - 2 * (3 / 2) : ℝ) = ‖x‖⁻¹ := by
      rw [← Real.rpow_neg_one]; norm_num
    rw [h3] at i2
    have h4 := Real.posLog_nonneg (x := (√θ * ‖x‖)⁻¹)
    calc _ ≤ (θ' - θ) * (C * (A * ‖x‖⁻¹ * Real.exp (-(√θ * ‖x‖ / 2)))) * 1 := by
          rw [mul_one]; gcongr
      _ ≤ (θ' - θ) * (C * (A * ‖x‖⁻¹ * Real.exp (-(√θ * ‖x‖ / 2)))) *
          (1 + Real.posLog (√θ * ‖x‖)⁻¹) := by gcongr; linarith
      _ = _ := by field_simp

end Kernels

theorem Bg.YukawaMass.proof : Bg.YukawaMass.Stmt := by
  refine ⟨fun θ hθ => ⟨(Kernels.memLp_yukawa hθ (by norm_num) (by norm_num)).integrable_sq,
    Kernels.integral_yukawa_sq hθ⟩, fun θ θ' hθ hθ' x hx =>
    ⟨Kernels.integrable_yukawa_mul_yukawa hθ hθ' x, Kernels.yukawa_sub_yukawa hθ hθ' hx⟩,
    fun θ hθ x hx => Kernels.hasDerivAt_gradient_yukawa hθ hx, ?_⟩
  obtain ⟨C1, h1, b1⟩ := Kernels.exists_difference_one
  obtain ⟨C2, h2, b2⟩ := Kernels.exists_difference_two
  obtain ⟨C3, h3, b3⟩ := Kernels.exists_difference_three
  refine ⟨C1 + C2 + C3, fun θ θ' x n hθ h hx hn hn' => ?_⟩
  have h0 : θ' - θ ≥ 0 := sub_nonneg.2 h
  have h4 := Real.posLog_nonneg (x := (√θ * ‖x‖)⁻¹)
  have mono : ∀ {C : ℝ}, C ≤ C1 + C2 + C3 → C * (θ' - θ) * ‖x‖ ^ 2 / ‖x‖ ^ n *
      (1 + Real.posLog (√θ * ‖x‖)⁻¹) * Real.exp (-(√θ * ‖x‖ / 2)) ≤
      (C1 + C2 + C3) * (θ' - θ) * ‖x‖ ^ 2 / ‖x‖ ^ n *
      (1 + Real.posLog (√θ * ‖x‖)⁻¹) * Real.exp (-(√θ * ‖x‖ / 2)) := fun hC => by gcongr
  interval_cases n
  · exact (b1 θ θ' x hθ h hx).trans (mono (by linarith))
  · exact (b2 θ θ' x hθ h hx).trans (mono (by linarith))
  · exact (b3 θ θ' x hθ h hx).trans (mono (by linarith))

end PlanarDrift
