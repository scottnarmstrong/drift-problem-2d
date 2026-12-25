module

public import PlanarDrift.Defs.Space
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! First properties of the space of drifts (`x.model.space`, `u.model.rep`; §1.1, §1.8): the
canonical representative `b x` of a drift `b` is a member of the class, bounded by one everywhere,
and measurable jointly in `(b, x)`; `Drift.ofField f` is the class of `f`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.Drift

theorem locallyIntegrable_coe (b : Drift) : LocallyIntegrable b.toLp volume := by
  have h1 : AEStronglyMeasurable b.toLp volume :=
    ⟨b.toLp, Lp.stronglyMeasurable b.toLp, .rfl⟩
  exact (memLp_top_of_bound h1 1 b.ae_norm_le).locallyIntegrable le_top

theorem norm_average_le (b : Drift) (x : Plane) (n : ℕ) : ‖b.average x n‖ ≤ 1 := by
  have h1 : (volume.real (Metric.closedBall x (1 / ((n : ℝ) + 1)))) ≠ 0 :=
    (ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ (by positivity)).ne'
      measure_closedBall_lt_top.ne).ne'
  have h2 := norm_setIntegral_le_of_norm_le_const_ae' (μ := volume) (C := 1)
    (s := Metric.closedBall x (1 / ((n : ℝ) + 1))) measure_closedBall_lt_top
    (b.ae_norm_le.mono fun x hx _ => hx)
  rw [average, setAverage_eq, norm_smul, norm_inv, Real.norm_of_nonneg measureReal_nonneg]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by field_simp)

/-- The representative is bounded by one at every point. -/
theorem norm_value_le (b : Drift) (x : Plane) : ‖b x‖ ≤ 1 := by
  unfold value
  split_ifs with h
  · exact le_of_tendsto (tendsto_nhds_limUnder h).norm (.of_forall fun n => b.norm_average_le x n)
  · simp

/-- The representative belongs to the class. -/
theorem value_ae_eq (b : Drift) : (b : Plane → Plane) =ᵐ[volume] b.toLp := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure Plane))
    b.locallyIntegrable_coe 1] with x hx
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  have h2 : Tendsto (b.average x) atTop (𝓝 (b.toLp x)) :=
    hx (fun _ => x) _ h1 (.of_forall fun n => Metric.mem_closedBall_self (by positivity))
  rw [value, ite_eq_left ⟨_, h2⟩]
  exact h2.limUnder_eq

theorem ext_ae {b c : Drift} (h : (b : Plane → Plane) =ᵐ[volume] c) : b = c := by
  refine toLp_injective (Lp.ext ?_)
  rw [EventuallyEq, ae_driftWeight]
  exact b.value_ae_eq.symm.trans (h.trans c.value_ae_eq)

/-- `Drift.ofField f` is the class of `f`. -/
theorem ofField_ae_eq {f : Plane → Plane} (hf : AEStronglyMeasurable f volume)
    (h : ∀ᵐ x, ‖f x‖ ≤ 1) : (ofField f : Plane → Plane) =ᵐ[volume] f := by
  refine (ofField f).value_ae_eq.trans ?_
  have h1 := (memLp_of_bound hf h).coeFn_toLp
  rw [EventuallyEq, ae_driftWeight] at h1
  unfold ofField
  rw [dite_eq_left ⟨hf, h⟩]
  exact h1

/-- A map from the space of drifts is continuous if it is continuous along sequences of drifts which
converge almost everywhere. This is the general lemma behind `u.model.cont`. -/
theorem continuous_of_ae {X : Type*} [TopologicalSpace X] {F : Drift → X}
    (h : ∀ (u : ℕ → Drift) (b : Drift), (∀ᵐ x, Tendsto (fun n => u n x) atTop (𝓝 (b x))) →
      Tendsto (fun n => F (u n)) atTop (𝓝 (F b))) : Continuous F := by
  refine continuous_iff_seqContinuous.2 fun u b hu => tendsto_of_subseq_tendsto fun ns hns => ?_
  have h1 : Tendsto (fun n => (u (ns n)).toLp) atTop (𝓝 b.toLp) :=
    (isometry_toLp.continuous.tendsto b).comp (hu.comp hns)
  obtain ⟨ms, _, hms⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  rw [ae_driftWeight] at hms
  refine ⟨ms, h _ b ?_⟩
  filter_upwards [hms, b.value_ae_eq, ae_all_iff.2 fun n => (u (ns n)).value_ae_eq]
    with x hx hb hun
  rw [hb]
  exact hx.congr fun n => (hun _).symm

theorem continuous_average (x : Plane) (n : ℕ) : Continuous fun b : Drift => b.average x n := by
  have h0 (b : Drift) : b.average x n = ⨍ y in Metric.closedBall x (1 / ((n : ℝ) + 1)), b y :=
    average_congr (ae_restrict_of_ae b.value_ae_eq.symm)
  simp only [h0, setAverage_eq]
  suffices h : Continuous fun b : Drift => ∫ y in Metric.closedBall x (1 / ((n : ℝ) + 1)), b y from
    (continuous_const_smul (volume.real (Metric.closedBall x (1 / ((n : ℝ) + 1))))⁻¹).comp h
  refine continuous_of_ae fun u b hu => ?_
  have hf : IsFiniteMeasure (volume.restrict (Metric.closedBall x (1 / ((n : ℝ) + 1)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => ?_)
    (integrable_const _) (fun k => .of_forall (u k).norm_value_le) (ae_restrict_of_ae hu)
  exact (u k).locallyIntegrable_coe.aestronglyMeasurable.congr (u k).value_ae_eq.symm |>.restrict

theorem stronglyMeasurable_average (b : Drift) (n : ℕ) :
    StronglyMeasurable fun x => b.average x n := by
  have h1 : MeasurableSet {q : Plane × Plane | dist q.2 q.1 ≤ 1 / ((n : ℝ) + 1)} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have h2 : StronglyMeasurable (Function.uncurry fun x y : Plane =>
      {q : Plane × Plane | dist q.2 q.1 ≤ 1 / ((n : ℝ) + 1)}.indicator
        (fun q => b.toLp q.2) (x, y)) :=
    ((Lp.stronglyMeasurable b.toLp).comp_measurable measurable_snd).indicator h1
  have h3 := h2.integral_prod_right (ν := (volume : Measure Plane))
  have h4 (x : Plane) : b.average x n = (volume.real (Metric.closedBall (0 : Plane)
      (1 / ((n : ℝ) + 1))))⁻¹ •
        ∫ y, {q : Plane × Plane | dist q.2 q.1 ≤ 1 / ((n : ℝ) + 1)}.indicator
          (fun q => b.toLp q.2) (x, y) := by
    rw [average, setAverage_eq, ← integral_indicator measurableSet_closedBall, measureReal_def,
      measureReal_def, Measure.addHaar_closedBall_center]
    rfl
  simp only [h4]
  exact (continuous_const_smul (volume.real (Metric.closedBall (0 : Plane)
    (1 / ((n : ℝ) + 1))))⁻¹).comp_stronglyMeasurable h3

/-- The value `b x` is measurable jointly in the drift and the point. -/
theorem measurable_value : Measurable fun q : Drift × Plane => q.1 q.2 := by
  have h1 (n : ℕ) : StronglyMeasurable fun q : Drift × Plane => q.1.average q.2 n :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun (b : Drift) x => b.average x n)
      (fun x => continuous_average x n)
      (fun b => (b.stronglyMeasurable_average n).measurable)).stronglyMeasurable
  have h2 : MeasurableSet {q : Drift × Plane | ∃ v, Tendsto (q.1.average q.2) atTop (𝓝 v)} :=
    StronglyMeasurable.measurableSet_exists_tendsto h1
  exact Measurable.ite h2 (StronglyMeasurable.limUnder h1).measurable measurable_const

theorem measurable_coe (b : Drift) : Measurable (b : Plane → Plane) := by
  have h : Measurable (Function.uncurry value) := measurable_value
  exact h.of_uncurry_left

end PlanarDrift.Drift
