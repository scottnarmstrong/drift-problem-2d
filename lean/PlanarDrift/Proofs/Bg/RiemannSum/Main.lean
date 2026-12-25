module

public import PlanarDrift.Statements.Bg.RiemannSum
public import PlanarDrift.Proofs.Flow.CouplingB.CellSum
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! `Bg.RiemannSum`, §13.2: the Riemann sums over `hℤ²` of a continuous function with compact
support converge to its integral. The plane is divided into the unit cells around the points of
`ℤ²` (`CouplingB.cell_compare`), after the change of variables `x = h y`. -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift

/-- The error of the Riemann sum at the mesh `h`, if `f` oscillates by at most `ε` at distance `h`
and vanishes, together with its values at distance `h`, outside the ball of radius `ρ`. -/
private lemma RiemannSum.error_le {f : Plane → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {h ρ ε : ℝ} (hh : 0 < h)
    (hosc : ∀ x y : Plane, ‖x - y‖ ≤ h → |f x - f y| ≤ ε)
    (hzero : ∀ x y : Plane, ‖x - y‖ ≤ h → ρ < ‖y‖ → f x = 0 ∧ f y = 0) :
    |h ^ 2 * ∑ᶠ z : Fin 2 → ℤ, f (h • latticePoint z) - ∫ x, f x|
      ≤ ε * volume.real (Metric.closedBall (0 : Plane) ρ) := by
  set B : Set Plane := Metric.closedBall (0 : Plane) ρ with hB
  have hF : Integrable fun y : Plane => f (h • y) :=
    (hf.integrable_of_hasCompactSupport hc).comp_smul hh.ne'
  have hind : Integrable (B.indicator fun _ : Plane => ε) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (Metric.isBounded_closedBall.measure_lt_top.ne))
  have hM : Integrable fun y : Plane => B.indicator (fun _ => ε) (h • y) := hind.comp_smul hh.ne'
  have hcmp : ∀ᵐ y : Plane, |f (h • latticePoint (CouplingB.nearest y)) - f (h • y)|
      ≤ B.indicator (fun _ => ε) (h • y) := by
    refine .of_forall fun y => ?_
    have hd : ‖h • latticePoint (CouplingB.nearest y) - h • y‖ ≤ h := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hh.le]
      exact (mul_le_mul_of_nonneg_left (CouplingB.norm_nearest_sub_le y) hh.le).trans_eq
        (mul_one h)
    by_cases hy : h • y ∈ B
    · rw [indicator_of_mem hy]
      exact hosc _ _ hd
    · rw [indicator_of_notMem hy]
      have hρ : ρ < ‖h • y‖ := by
        simpa [hB] using hy
      obtain ⟨h1, h2⟩ := hzero _ _ hd hρ
      simp [h1, h2]
  obtain ⟨hs, hle⟩ := CouplingB.cell_compare
    (a := fun z => f (h • latticePoint z)) hF hM hcmp
  have hfin : (Function.support fun z : Fin 2 → ℤ => f (h • latticePoint z)).Finite := by
    have hsub : (Function.support fun z : Fin 2 → ℤ => f (h • latticePoint z)) ⊆
        Set.pi univ fun i : Fin 2 => Icc (-⌈ρ / h⌉) ⌈ρ / h⌉ := by
      intro z hz i _
      have hn : ‖h • latticePoint z‖ ≤ ρ := by
        by_contra hcon
        exact hz (hzero (h • latticePoint z) (h • latticePoint z)
          (by simpa using hh.le) (not_le.1 hcon)).1
      have hi : h * |(z i : ℝ)| ≤ ρ := by
        have := (PiLp.norm_apply_le (h • latticePoint z) i).trans hn
        simpa [latticePoint, abs_of_pos hh] using this
      have hi' : |(z i : ℝ)| ≤ (⌈ρ / h⌉ : ℝ) :=
        ((le_div_iff₀' hh).2 hi).trans (Int.le_ceil _)
      exact abs_le.1 (by exact_mod_cast hi')
    exact (Set.Finite.pi fun _ => finite_Icc _ _).subset hsub
  have hscale (g : Plane → ℝ) : ∫ y : Plane, g (h • y) = (h ^ 2)⁻¹ * ∫ x, g x := by
    rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin, smul_eq_mul,
      abs_of_nonneg (by positivity)]
  rw [tsum_eq_finsum hfin, hscale f, hscale (B.indicator fun _ => ε),
    integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul] at hle
  have h2 : (0 : ℝ) < h ^ 2 := by positivity
  have e : h ^ 2 * ∑ᶠ z : Fin 2 → ℤ, f (h • latticePoint z) - ∫ x, f x =
      h ^ 2 * (∑ᶠ z : Fin 2 → ℤ, f (h • latticePoint z) - (h ^ 2)⁻¹ * ∫ x, f x) := by
    rw [mul_sub, mul_inv_cancel_left₀ h2.ne']
  rw [e, abs_mul, abs_of_pos h2]
  refine (mul_le_mul_of_nonneg_left hle h2.le).trans_eq ?_
  rw [mul_inv_cancel_left₀ h2.ne', mul_comm]

/-- The Riemann sums over `hℤ²` converge, §13.2. -/
theorem Bg.RiemannSum.proof : Bg.RiemannSum.Stmt := by
  intro f hf hc
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Plane)
  have hsupp : ∀ x : Plane, R < ‖x‖ → f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h =>
      not_le.2 hx (mem_closedBall_zero_iff.1 (hR h))
  set V : ℝ := volume.real (Metric.closedBall (0 : Plane) (R + 1)) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  set ε : ℝ := η / (V + 1) with hε
  have hε0 : 0 < ε := div_pos hη (by linarith)
  obtain ⟨δ, hδ0, hδ⟩ :=
    Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hf) ε hε0
  refine ⟨min δ 1, lt_min hδ0 one_pos, fun h hh hhd => ?_⟩
  have hh0 : (0 : ℝ) < h := hh
  rw [Real.dist_eq, sub_zero, abs_of_pos hh0, lt_min_iff] at hhd
  rw [Real.dist_eq]
  refine (RiemannSum.error_le (ρ := R + 1) (ε := ε) hf hc hh0 (fun x y hxy => ?_)
    (fun x y hxy hy => ?_)).trans_lt ?_
  · rw [← Real.dist_eq]
    exact (hδ (by rw [dist_eq_norm]; exact hxy.trans_lt hhd.1)).le
  · have h1 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := norm_le_norm_add_norm_sub x y
    exact ⟨hsupp x (by linarith [hhd.2]), hsupp y (by linarith)⟩
  · calc ε * V < ε * (V + 1) := mul_lt_mul_of_pos_left (lt_add_one V) hε0
      _ = η := div_mul_cancel₀ η (by linarith)

end PlanarDrift
