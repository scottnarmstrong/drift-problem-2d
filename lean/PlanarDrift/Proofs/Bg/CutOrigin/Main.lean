module

public import PlanarDrift.Statements.Bg.RiemannSum
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! `Bg.CutOrigin`, §13.2: the test functions which vanish near the origin are dense in `L²` among
the test functions. One takes `ψ = φ (1 - χ)` with a cut-off `χ` at the scale `c`. -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift

/-- The functions which vanish near the origin are dense, §13.2. -/
theorem Bg.CutOrigin.proof : Bg.CutOrigin.Stmt := by
  intro φ hφ ε hε
  obtain ⟨M, hM⟩ := hφ.compact.exists_bound_of_continuous hφ.contDiff.continuous
  have hlim : Tendsto
      (fun c : ℝ => M ^ 2 * volume.real (Metric.closedBall (0 : Plane) (2 * c)))
      (𝓝[>] 0) (𝓝 0) := by
    have h : ∀ c ∈ Ioi (0 : ℝ), M ^ 2 * volume.real (Metric.closedBall (0 : Plane) (2 * c)) =
        M ^ 2 * ((2 * c) ^ 2 * volume.real (Metric.ball (0 : Plane) 1)) := by
      intro c hc
      have hc : (0 : ℝ) < c := hc
      rw [Measure.real, Measure.addHaar_closedBall _ _ (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
      rfl
    refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun c hc => (h c hc).symm) ?_
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : Continuous fun c : ℝ =>
        M ^ 2 * ((2 * c) ^ 2 * volume.real (Metric.ball (0 : Plane) 1)) := by
      fun_prop
    simpa using this.tendsto 0
  obtain ⟨c, h1, hc⟩ := ((hlim.eventually_le_const hε).and self_mem_nhdsWithin).exists
  have hc : (0 : ℝ) < c := hc
  let χ : ContDiffBump (0 : Plane) := ⟨c, 2 * c, hc, by linarith⟩
  refine ⟨fun x => φ x * (1 - χ x), ⟨hφ.contDiff.mul (contDiff_const.sub χ.contDiff),
    hφ.compact.mul_right, subset_univ _⟩, ⟨c, hc, fun x hx => ?_⟩, ?_⟩
  · have : χ x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp [this]
  refine le_trans ?_ h1
  have h2 : ∀ x, (φ x - φ x * (1 - χ x)) ^ 2 ≤
      (Metric.closedBall (0 : Plane) (2 * c)).indicator (fun _ => M ^ 2) x := by
    intro x
    have e : φ x - φ x * (1 - χ x) = φ x * χ x := by ring
    rw [e]
    by_cases hx : x ∈ Metric.closedBall (0 : Plane) (2 * c)
    · rw [indicator_of_mem hx, mul_pow]
      have a1 : φ x ^ 2 ≤ M ^ 2 := by
        have := abs_le.1 (hM x)
        exact sq_le_sq' this.1 this.2
      have a2 : χ x ^ 2 ≤ 1 := pow_le_one₀ χ.nonneg χ.le_one
      exact (mul_le_mul a1 a2 (sq_nonneg _) (sq_nonneg _)).trans_eq (mul_one _)
    · rw [indicator_of_notMem hx]
      have : χ x = 0 := χ.zero_of_le_dist (not_le.1 fun h => hx (Metric.mem_closedBall.2 h)).le
      simp [this]
  calc ∫ x, (φ x - φ x * (1 - χ x)) ^ 2
      ≤ ∫ x, (Metric.closedBall (0 : Plane) (2 * c)).indicator (fun _ => M ^ 2) x := by
        refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) ?_ (.of_forall h2)
        exact (integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_const (Metric.isBounded_closedBall.measure_lt_top.ne))
    _ = M ^ 2 * volume.real (Metric.closedBall (0 : Plane) (2 * c)) := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]

end PlanarDrift
