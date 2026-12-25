module

public import PlanarDrift.Proofs.Model.Covariance.Fields
public import PlanarDrift.Proofs.Model.SetupCovariance
import PlanarDrift.Proofs.Bg.Basic.Vector

/-! Proof of `Covariance.Decay.Stmt`, (5.8), §5.2. Instead of the field `𝐝_m` of the
paper, which stops the particle at the boundary of `B_m(x)`, we use the field `𝐝` of the drift cut
off to `B_m(x)`. The laws of `X_{T_r}` for the two drifts are close in total variation by
`Gauge.Local`, and the mass far from `x` is small by `Resolvent.Law`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace CovFields

variable {η r : ℝ}

section

variable (hM : Model.Measurable.Stmt.{0}) (hL : Resolvent.Law.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
include hM hL hη hr

theorem integrable_toReal_lawDensity (b : Drift) (x : Plane) :
    Integrable fun z => (lawDensity η b r x z).toReal :=
  ⟨(measurable_lawDensity_right hM hr b x).ennreal_toReal.aestronglyMeasurable,
    (lintegral_toReal_lawDensity hM hL hη hr b x).trans_lt ENNReal.one_lt_top⟩

/-- The total variation of the difference of two laws is a difference of two means. -/
theorem exists_sign (b b' : Drift) (x : Plane) : ∃ f : Plane → ℝ, Measurable f ∧
    (∀ z, |f z| ≤ 1) ∧
    ∫⁻ z, ‖(lawDensity η b r x z).toReal - (lawDensity η b' r x z).toReal‖ₑ =
      ENNReal.ofReal (resolventMean η b r f x - resolventMean η b' r f x) := by
  set k := fun z => (lawDensity η b r x z).toReal with hk
  set k' := fun z => (lawDensity η b' r x z).toReal with hk'
  have mk : Measurable k := (measurable_lawDensity_right hM hr b x).ennreal_toReal
  have mk' : Measurable k' := (measurable_lawDensity_right hM hr b' x).ennreal_toReal
  have ik : Integrable k := integrable_toReal_lawDensity hM hL hη hr b x
  have ik' : Integrable k' := integrable_toReal_lawDensity hM hL hη hr b' x
  classical
  let f : Plane → ℝ := fun z => if k' z ≤ k z then 1 else -1
  have mf : Measurable f := Measurable.ite (measurableSet_le mk' mk) measurable_const
    measurable_const
  have hf : ∀ z, |f z| ≤ 1 := fun z => by
    by_cases h : k' z ≤ k z <;> simp [f, h]
  have i1 : Integrable fun z => k z * f z := ik.mul_bdd (c := 1) mf.aestronglyMeasurable
    (.of_forall hf)
  have i2 : Integrable fun z => k' z * f z := ik'.mul_bdd (c := 1) mf.aestronglyMeasurable
    (.of_forall hf)
  refine ⟨f, mf, hf, ?_⟩
  rw [resolventMean, resolventMean, integral_law hM hL hη hr, integral_law hM hL hη hr]
  simp only [smul_eq_mul]
  rw [← integral_sub i1 i2]
  have e : ∀ z, k z * f z - k' z * f z = ‖k z - k' z‖ := fun z => by
    rw [Real.norm_eq_abs]
    by_cases h : k' z ≤ k z
    · simp [f, h, abs_of_nonneg (sub_nonneg.2 h)]
    · simp only [f, h, ite_false]
      rw [abs_of_neg (sub_neg.2 (not_le.1 h))]; ring
  simp only [e]
  exact (ofReal_integral_norm_eq_lintegral_enorm (ik.sub ik')).symm

theorem lintegral_metField_sub_le (b b' : Drift) (x : Plane) :
    ∫⁻ z, ‖metField η b r x z - metField η b' r x z‖ₑ ≤
      (∫⁻ z, ‖(lawDensity η b r x z).toReal - (lawDensity η b' r x z).toReal‖ₑ) +
        ∫⁻ z, ‖b z - b' z‖ₑ ∂(resolventLaw η b' r x) := by
  have mk := (measurable_lawDensity_right (η := η) hM hr b x).ennreal_toReal
  have mk' := measurable_lawDensity_right (η := η) hM hr b' x
  have mb : Measurable fun z => ‖b z - b' z‖ₑ := (b.measurable_coe.sub b'.measurable_coe).enorm
  have mkk : Measurable fun z =>
      ‖(lawDensity η b r x z).toReal - (lawDensity η b' r x z).toReal‖ₑ :=
    (mk.sub mk'.ennreal_toReal).enorm
  rw [resolventLaw_eq, lintegral_withDensity_eq_lintegral_mul _ mk' mb,
    ← lintegral_add_left mkk]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_lawDensity_lt_top hM hL hη hr b' x] with z hz
  have e : metField η b r x z - metField η b' r x z =
      ((lawDensity η b r x z).toReal - (lawDensity η b' r x z).toReal) • b z +
        (lawDensity η b' r x z).toReal • (b z - b' z) := by
    simp only [metField]; module
  rw [e]
  refine (enorm_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
  · rw [enorm_smul]
    refine mul_le_of_le_one_right' ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (b.norm_value_le z)
  · rw [enorm_smul, Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz.ne]
    rfl

end

/-- The cost of the cut-off of the drift to `B_m(x)`, for every realization: the first estimate
after (5.9). -/
theorem exists_metDrift_cut (hM : Model.Measurable.Stmt.{0}) (hL : Resolvent.Law.Stmt)
    (hG : Gauge.Local.Stmt) (A : ℝ) : ∃ K c : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (η r : ℝ), 0 ≤ η → 0 < r →
      η * r ≤ A → ∀ (b : Drift) (x : Plane) (m : ℝ), 0 ≤ m →
      ∫⁻ y, ‖metDrift η b r x y - metDrift η (Drift.cut (Metric.ball x m) b) r x y‖ₑ ≤
        ENNReal.ofReal (K * Real.exp (-(c * m / r))) := by
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := hG A
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := hL A
  refine ⟨|C₁| + 2 * |C₂|, min c₁ c₂, lt_min hc₁ hc₂, by positivity,
    fun η r hη hr hA b x m hm => ?_⟩
  have hU : MeasurableSet (Metric.ball x m) := Metric.isOpen_ball.measurableSet
  set b' := Drift.cut (Metric.ball x m) b with hb'
  have hcut := Drift.cut_ae_eq b hU
  have hexp (c' : ℝ) (h : min c₁ c₂ ≤ c') :
      Real.exp (-(c' * m / r)) ≤ Real.exp (-(min c₁ c₂ * m / r)) := by gcongr
  rw [metDrift_eq_smooth hM hL hη hr, metDrift_eq_smooth hM hL hη hr]
  refine (lintegral_smooth_sub_le hr (measurable_metField hM hr b x)
    (measurable_metField hM hr b' x) (integrable_metField hM hL hη hr b x)
    (integrable_metField hM hL hη hr b' x)).trans
    ((lintegral_metField_sub_le hM hL hη hr b b' x).trans ?_)
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ ?_
  · obtain ⟨f, mf, hf, e⟩ := exists_sign hM hL hη hr b b' x
    rw [e]
    have h3 : ∀ᵐ y ∂volume.restrict (Metric.ball x m), b y = b' y := by
      rw [ae_restrict_iff' hU]
      filter_upwards [hcut] with y hy hyU
      rw [hb', hy, indicator_of_mem hyU]
    have h4 := ((h₁ η r b b' hη hr hA b.measurable_coe b.norm_value_le b'.measurable_coe
      b'.norm_value_le x m hm h3).1 f 1 mf.aestronglyMeasurable (.of_forall hf)).1
    refine ENNReal.ofReal_le_ofReal (((le_abs_self _).trans h4).trans ?_)
    rw [mul_one]
    exact mul_le_mul (le_abs_self _) (hexp _ (min_le_left _ _)) (Real.exp_pos _).le
      (abs_nonneg _)
  · have hbd : ∀ᵐ z ∂(resolventLaw η b' r x), ‖b z - b' z‖ₑ ≤
        ENNReal.ofReal (2 * Real.exp (-(c₂ * m / r))) *
          ENNReal.ofReal (Real.exp (c₂ * ‖z - x‖ / r)) := by
      filter_upwards [(ac_law (b' : Plane → Plane) x).ae_le hcut] with z hz
      rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hzU : z ∈ Metric.ball x m
      · rw [hb', hz, indicator_of_mem hzU, sub_self, norm_zero]
        positivity
      · have h3 : m ≤ ‖z - x‖ := by
          rw [← dist_eq_norm]; exact not_lt.1 hzU
        have h4 : (1 : ℝ) ≤ Real.exp (-(c₂ * m / r)) * Real.exp (c₂ * ‖z - x‖ / r) := by
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          rw [neg_add_eq_sub, sub_nonneg]
          gcongr
        calc ‖b z - b' z‖ ≤ 1 + 1 :=
              (norm_sub_le _ _).trans (add_le_add (b.norm_value_le z) (b'.norm_value_le z))
          _ ≤ _ := by rw [mul_assoc]; linarith
    refine (lintegral_mono_ae hbd).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right ((h₂ η r b' hη hr hA b'.measurable_coe b'.norm_value_le).2 x).2
      _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := hexp _ (min_le_right _ _)
    calc 2 * Real.exp (-(c₂ * m / r)) * C₂ ≤ 2 * Real.exp (-(min c₁ c₂ * m / r)) * |C₂| :=
          (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans (by gcongr)
      _ = _ := by ring

section

variable (hM : Model.Measurable.Stmt.{0}) (hL : Resolvent.Law.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
include hM hL hη hr

theorem measurable_metDrift_apply (i : Fin 2) (x : Plane) :
    Measurable fun p : Drift × Plane => metDrift η p.1 r x p.2 i := by
  have h1 : Measurable fun p : Drift × Plane => (p.1, x, p.2) := by fun_prop
  have h2 := (measurable_metDrift (η := η) hM hL hη hr).comp h1
  simp only [Function.comp_def] at h2
  exact (Basic.measurable_coord i).comp h2

theorem measurable_metDrift_cut (i : Fin 2) (x : Plane) {W : Set Plane} (hW : MeasurableSet W) :
    Measurable fun p : Drift × Plane => metDrift η (Drift.cut W p.1) r x p.2 i := by
  have h1 : Measurable fun p : Drift × Plane => (Drift.cut W p.1, p.2) :=
    ((Drift.continuous_cut hW).measurable.comp measurable_fst).prodMk measurable_snd
  have h2 := (measurable_metDrift_apply hM hL hη hr i x).comp h1
  simp only [Function.comp_def] at h2
  exact h2

/-- The value at `y` for the drift in `W` is determined by the drift in `W`. -/
theorem measurable_sigma_metDrift (i : Fin 2) (x y : Plane) (W : Set Plane) :
    Measurable[Drift.sigma W] fun b : Drift => metDrift η (Drift.cut W b) r x y i := by
  have h1 : Measurable fun b : Drift => (b, y) := by fun_prop
  have h2 := (measurable_metDrift_apply hM hL hη hr i x).comp h1
  simp only [Function.comp_def] at h2
  exact h2.comp (comap_measurable (Drift.cut W))

end

end CovFields

open CovFields in
/-- (5.8), §5.2. -/
theorem Covariance.Decay.proof_of (hM : Model.Measurable.Stmt.{0}) (hL : Resolvent.Law.Stmt)
    (hG : Gauge.Local.Stmt) : Covariance.Decay.Stmt := by
  intro A
  obtain ⟨K, c, hc, hK, h⟩ := exists_metDrift_cut hM hL hG A
  refine ⟨4 * (K + 1), c / 2, by positivity, fun μ _ Q η r hμ hη hr hA i j x x' => ?_⟩
  have mD := measurable_metDrift_apply hM hL hη hr
  have hb (i : Fin 2) (x : Plane) (b : Drift) : ∫⁻ y, ‖metDrift η b r x y i‖ₑ ≤ 1 :=
    (lintegral_mono fun y => enorm_apply_le _ i).trans (lintegral_metDrift_le hM hL hη hr b x)
  rcases lt_or_ge (dist x x') 1 with hd | hd
  · refine (lintegral_cov_le (X := fun (b : Drift) y => metDrift η b r x y i)
      (Y := fun (b : Drift) y => metDrift η b r x' y j) (X' := fun _ _ => 0) (Y' := fun _ _ => 0)
      (mD i x) (mD j x')
      measurable_const measurable_const (hb i x) (hb j x') (by simp) (by simp) (δ := 1)
      (by simpa using hb i x) (by simpa using hb j x')
      fun _ _ => indepFun_const_left _ _).trans ?_
    have h1 : 1 ≤ Real.exp (-(c / 2 * (dist x x' - 1) / r)) := by
      refine Real.one_le_exp ?_
      rw [← neg_div, ← mul_neg]
      have : 0 ≤ -(dist x x' - 1) := by linarith
      positivity
    rw [mul_one, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  · set m := (dist x x' - 1) / 2 with hm
    have hm0 : 0 ≤ m := by rw [hm]; linarith
    set U := Metric.ball x m
    set V := Metric.ball x' m
    have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
    have hV : MeasurableSet V := Metric.isOpen_ball.measurableSet
    have mC := measurable_metDrift_cut hM hL hη hr
    have hdiff (i : Fin 2) (x : Plane) (b : Drift) :
        ∫⁻ y, ‖metDrift η b r x y i - metDrift η (Drift.cut (Metric.ball x m) b) r x y i‖ₑ ≤
          ENNReal.ofReal (K * Real.exp (-(c * m / r))) :=
      (lintegral_mono fun y => by
        rw [← PiLp.sub_apply]; exact enorm_apply_le _ i).trans (h η r hη hr hA b x m hm0)
    have hind (y y' : Plane) : IndepFun (fun b : Drift => metDrift η (Drift.cut U b) r x y i)
        (fun b : Drift => metDrift η (Drift.cut V b) r x' y' j) μ := by
      have hX1 := measurable_sigma_metDrift hM hL hη hr i x y U
      have hY1 := measurable_sigma_metDrift hM hL hη hr j x' y' V
      refine indep_of_indep_of_le_left (indep_of_indep_of_le_right
        (hμ.independent U V Metric.isOpen_ball Metric.isOpen_ball fun y hy z hz => ?_)
        hY1.comap_le) hX1.comap_le
      have h1 := Metric.mem_ball.1 hy
      have h2 := Metric.mem_ball.1 hz
      have h3 := dist_triangle4 x y z x'
      rw [dist_comm x y] at h3
      have h4 : dist x x' = 1 + 2 * m := by rw [hm]; ring
      linarith
    refine (lintegral_cov_le (X := fun (b : Drift) y => metDrift η b r x y i)
      (Y := fun (b : Drift) y => metDrift η b r x' y j)
      (X' := fun (b : Drift) y => metDrift η (Drift.cut U b) r x y i)
      (Y' := fun (b : Drift) y => metDrift η (Drift.cut V b) r x' y j)
      (mD i x) (mD j x') (mC i x hU) (mC j x' hV) (hb i x) (hb j x')
      (fun b => hb i x _) (fun b => hb j x' _) (hdiff i x) (hdiff j x') hind).trans ?_
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : c / 2 * (dist x x' - 1) / r = c * m / r := by rw [hm]; ring
    rw [h5]
    have := Real.exp_pos (-(c * m / r))
    nlinarith

end PlanarDrift
