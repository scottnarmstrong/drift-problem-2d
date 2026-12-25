module

public import PlanarDrift.Proofs.Model.SetupMaps

/-! The value of a drift at a point of an open set `U` is determined by the drift in `U`
(for `u.model.mean`, §7.8). -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift.Drift

/-- The value at a point of an open set does not change if the drift is cut to the set. -/
theorem cut_value {U : Set Plane} (hU : IsOpen U) (b : Drift) {x : Plane} (hx : x ∈ U) :
    cut U b x = b x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have h1 : (cut U b).average x =ᶠ[atTop] b.average x := by
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn
    have hs : Metric.closedBall x (1 / ((n : ℝ) + 1)) ⊆ U :=
      (Metric.closedBall_subset_ball hn).trans hball
    refine average_congr ?_
    filter_upwards [ae_restrict_of_ae (cut U b).value_ae_eq, ae_restrict_of_ae b.value_ae_eq,
      ae_restrict_of_ae (cut_ae_eq b hU.measurableSet),
      ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y h1 h2 h3 h4
    rw [← h1, ← h2, h3, indicator_of_mem (hs h4)]
  have h2 : (∃ v, Tendsto ((cut U b).average x) atTop (𝓝 v)) ↔
      ∃ v, Tendsto (b.average x) atTop (𝓝 v) :=
    exists_congr fun v => tendsto_congr' h1
  have h3 : limUnder atTop ((cut U b).average x) = limUnder atTop (b.average x) := by
    rw [limUnder, limUnder, map_congr h1]
  change (cut U b).value x = b.value x
  classical
  unfold value
  exact if_congr h2 h3 rfl

/-- For a fixed point the value of the drift is measurable. -/
theorem measurable_eval (x : Plane) : Measurable fun b : Drift => b x := by
  have h : Measurable (Function.uncurry value) := measurable_value
  exact h.of_uncurry_right

private theorem comp_aux {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {F : β → γ → δ} (hF : Measurable (Function.uncurry F))
    {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => F (f a) (g a) :=
  hF.comp (hf.prodMk hg)

/-- The value of a measurable drift at a measurable point is measurable. -/
theorem measurable_value_comp {α : Type*} [MeasurableSpace α] {f : α → Drift} {g : α → Plane}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => f a (g a) :=
  comp_aux (F := value) measurable_value hf hg

theorem measurable_sigma_eval {U : Set Plane} (hU : IsOpen U) {x : Plane} (hx : x ∈ U) :
    Measurable[sigma U] fun b : Drift => b x :=
  measurable_sigma (measurable_eval x) fun b => cut_value hU b hx

end PlanarDrift.Drift
