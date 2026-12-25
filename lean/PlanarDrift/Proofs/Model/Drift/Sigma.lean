module

public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Statements.Model.Drift

/-! Proof of `Drift.Sigma.Stmt` (`u.model.sigma`, §1.1, §1.8). The integrals of the drift over the
closed disks with centres in a countable dense set and radii `1/(k+1)` are a measurable
injective map
to a standard Borel space, hence a measurable embedding (Lusin–Souslin). -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace

namespace PlanarDrift

namespace Drift

/-- The integrals of the drift over a bounded set are continuous in the drift. -/
theorem continuous_setIntegral {E : Set Plane} (hE : Bornology.IsBounded E) :
    Continuous fun b : Drift => ∫ y in E, b y := by
  refine continuous_of_ae fun u b h => ?_
  have : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (u n).measurable_coe.aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun x => (u n).norm_value_le x) (ae_restrict_of_ae h)

/-- The integral over a disk is continuous in the centre. -/
private theorem continuous_disk (b : Drift) {r : ℝ} (hr : 0 < r) :
    Continuous fun x : Plane => ∫ y in Metric.closedBall x r, b y := by
  simp_rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hs : ∀ᵐ y : Plane, dist y x ≠ r := by
    have := Measure.addHaar_sphere_of_ne_zero (volume : Measure Plane) x hr.ne'
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with y hy h
    exact hy (Metric.mem_sphere.2 h)
  have hint : Integrable ((Metric.closedBall x (r + 1)).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun x' => (b.measurable_coe.indicator
      Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable) ?_ hint ?_
  · filter_upwards [Metric.ball_mem_nhds x one_pos] with x' hx'
    refine .of_forall fun y => ?_
    by_cases hy : y ∈ Metric.closedBall x' r
    · have h1 : y ∈ Metric.closedBall x (r + 1) := by
        have h2 := dist_triangle y x' x
        have h3 := Metric.mem_ball.1 hx'
        have h4 := Metric.mem_closedBall.1 hy
        exact Metric.mem_closedBall.2 (by linarith)
      rw [indicator_of_mem hy, indicator_of_mem h1]
      exact b.norm_value_le y
    · rw [indicator_of_notMem hy, norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  · filter_upwards [hs] with y hy
    have hc : Tendsto (fun x' => dist y x') (𝓝 x) (𝓝 (dist y x)) :=
      (continuous_const.dist continuous_id).tendsto x
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hy with h | h
    · filter_upwards [hc.eventually_lt_const h] with x' hx'
      rw [indicator_of_mem (Metric.mem_closedBall.2 h.le),
        indicator_of_mem (Metric.mem_closedBall.2 hx'.le)]
    · filter_upwards [hc.eventually_const_lt h] with x' hx'
      rw [indicator_of_notMem fun hm => h.not_ge (Metric.mem_closedBall.1 hm),
        indicator_of_notMem fun hm => hx'.not_ge (Metric.mem_closedBall.1 hm)]

private abbrev disk (q : ℕ × ℕ) : Set Plane :=
  Metric.closedBall (denseSeq Plane q.1) (1 / ((q.2 : ℝ) + 1))

private theorem disk_bounded (q : ℕ × ℕ) : Bornology.IsBounded (disk q) :=
  Metric.isBounded_closedBall

private theorem disks_injective :
    Function.Injective fun (b : Drift) (q : ℕ × ℕ) => ∫ y in disk q, b y := by
  intro b c h
  have h1 (n : ℕ) (x : Plane) : ∫ y in Metric.closedBall x (1 / ((n : ℝ) + 1)), b y =
      ∫ y in Metric.closedBall x (1 / ((n : ℝ) + 1)), c y := by
    have hr : 0 < 1 / ((n : ℝ) + 1) := by positivity
    refine congrFun ((denseRange_denseSeq Plane).equalizer (continuous_disk b hr)
      (continuous_disk c hr) (funext fun k => congrFun h (k, n))) x
  refine ext_ae (.of_forall fun x => ?_)
  have h2 : b.average x = c.average x := by
    funext n
    have h0 (b : Drift) : b.average x n = ⨍ y in Metric.closedBall x (1 / ((n : ℝ) + 1)), b y :=
      average_congr (ae_restrict_of_ae b.value_ae_eq.symm)
    rw [h0, h0, setAverage_eq, setAverage_eq, h1]
  change b.value x = c.value x
  rw [value, value, h2]

/-- An integral of the drift over a subset of `U` does not change if the drift is cut to `U`. -/
theorem setIntegral_cut {U : Set Plane} (hU : MeasurableSet U) (b : Drift) (E : Set Plane) :
    ∫ y in E, cut U b y = ∫ y in E ∩ U, b y := by
  rw [integral_congr_ae (ae_restrict_of_ae (cut_ae_eq b hU)), setIntegral_indicator hU]

end Drift

open Drift in
theorem Drift.Sigma.proof : Drift.Sigma.Stmt := by
  intro U hU
  refine le_antisymm ?_ ?_
  · have he : MeasurableEmbedding fun (b : Drift) (q : ℕ × ℕ) => ∫ y in disk q, b y :=
      (Measurable.of_eval fun q =>
        (continuous_setIntegral (disk_bounded q)).measurable).measurableEmbedding disks_injective
    have h1 : sigma U = MeasurableSpace.comap
        (fun (b : Drift) (q : ℕ × ℕ) => ∫ y in disk q, cut U b y) inferInstance := by
      rw [sigma, ← he.comap_eq, MeasurableSpace.comap_comp]
      rfl
    let g : (BoundedBorel U → Plane) → ℕ × ℕ → Plane := fun F q =>
      F ⟨disk q ∩ U, Metric.isClosed_closedBall.measurableSet.inter hU,
        (disk_bounded q).subset inter_subset_left, inter_subset_right⟩
    have hg : Measurable g := Measurable.of_eval fun q => measurable_pi_apply _
    have h2 : (fun (b : Drift) (q : ℕ × ℕ) => ∫ y in disk q, cut U b y) =
        g ∘ fun b : Drift => restrictField U b :=
      funext fun b => funext fun q => setIntegral_cut hU b _
    rw [h1, h2, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  · have h1 : Measurable[sigma U] fun b : Drift => restrictField U b := by
      refine measurable_sigma (Measurable.of_eval fun E : BoundedBorel U =>
        (continuous_setIntegral E.2.2.1).measurable) fun b => funext fun E => ?_
      change ∫ y in E.1, cut U b y = ∫ y in E.1, b y
      rw [setIntegral_cut hU, inter_eq_left.2 E.2.2.2]
    exact h1.comap_le

end PlanarDrift
