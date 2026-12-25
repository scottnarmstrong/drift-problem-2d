module

public import PlanarDrift.Proofs.Bg.Kernels.Radial
public import PlanarDrift.Proofs.Flow.Units.Moments
public import PlanarDrift.Proofs.Model.SetupExchange
public import PlanarDrift.Statements.Model.Covariance
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The covariances of the integrals of `𝖯_r b` over the unit squares with centres in `ℤ²`, for the
second clause of `Flow.Observables` (§7.4, §7.7): their sum is the integral of (1.10),
since the squares cover the plane and the covariances are periodic. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowUnits

variable {η r : ℝ}

/-- `𝖯_r b(x)` is measurable in the drift and the point. -/
theorem measurable_mean (hL : Resolvent.Law.Stmt) (hM : Model.Measurable.Stmt.{0}) (hη : 0 ≤ η)
    (hr : 0 < r) : Measurable fun q : Drift × Plane => resolventMean η q.1 r q.1 q.2 := by
  have h0 := (hM Drift (fun b => b) η (r ^ 2)⁻¹ Drift.measurable_value
    fun b x => b.norm_value_le x).1 (by positivity)
  have h1 : Measurable fun q : Drift × Plane => resolventLaw η q.1 r q.2 := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [resolventLaw, green, Measure.smul_apply, withDensity_apply _ hs, smul_eq_mul]
    refine Measurable.const_mul ?_ _
    have h4 : Measurable fun p : (Drift × Plane) × Plane => (p.1.1, p.1.2, p.2) := by fun_prop
    have h5 := h0.comp h4
    simp only [Function.comp_def] at h5
    exact h5.lintegral_prod_right'
  let κ : Kernel (Drift × Plane) Plane := ⟨_, h1⟩
  have : IsMarkovKernel κ := ⟨fun q => isProb_law hL hη hr q.1 q.2⟩
  have h2 : StronglyMeasurable fun p : (Drift × Plane) × Plane => p.1.1 p.2 := by
    have h' : Measurable fun p : (Drift × Plane) × Plane => (p.1.1, p.2) := by fun_prop
    have h := Drift.measurable_value.comp h'
    simp only [Function.comp_def] at h
    exact h.stronglyMeasurable
  exact (h2.integral_kernel_prod_right' (κ := κ)).measurable

theorem norm_mean_le (hL : Resolvent.Law.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (b : Drift)
    (x : Plane) : ‖resolventMean η b r b x‖ ≤ 1 := by
  have := isProb_law hL hη hr b x
  have h := norm_integral_le_of_norm_le_const (μ := resolventLaw η b r x)
    (.of_forall b.norm_value_le)
  rwa [probReal_univ, mul_one] at h

/-- Covariances of a jointly measurable random function are measurable. -/
private theorem measurable_cov {μ : Measure Drift} [SFinite μ] {f : Drift → Plane → ℝ}
    (hf : Measurable fun q : Drift × Plane => f q.1 q.2) :
    Measurable fun q : Plane × Plane => cov[fun b => f b q.1, fun b => f b q.2; μ] := by
  have m1 : Measurable fun x : Plane => ∫ b, f b x ∂μ :=
    (hf.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have m2 {g : Plane × Plane → Plane} (hg : Measurable g) :
      Measurable fun p : Drift × Plane × Plane => f p.1 (g p.2) - ∫ b, f b (g p.2) ∂μ := by
    have h1 : Measurable fun p : Drift × Plane × Plane => (p.1, g p.2) :=
      measurable_fst.prodMk (hg.comp measurable_snd)
    exact (hf.comp h1).sub (m1.comp (hg.comp measurable_snd))
  exact (((m2 measurable_fst).mul (m2 measurable_snd)).stronglyMeasurable
    |>.integral_prod_left' (μ := μ)).measurable

section kernel

variable {c : Plane × Plane → ℝ} {C κ : ℝ}

/-- An exponentially decaying function of two points, in the variables of (1.1). -/
private theorem integrable_shear (hc : Measurable c) (hκ : 0 < κ)
    (hb : ∀ x x', |c (x, x')| ≤ C * Real.exp (-(κ * (dist x x' - 1)))) (ν : Measure Plane)
    [IsFiniteMeasure ν] : Integrable (fun q : Plane × Plane => c (q.1, q.1 + q.2))
      (ν.prod volume) := by
  have he : Integrable fun z : Plane => Real.exp (-(κ * ‖z‖)) := by
    simpa using Kernels.integrable_norm_rpow_mul_exp (a := 0) two_pos hκ
  have hi : Integrable (fun q : Plane × Plane => |C| * Real.exp κ * Real.exp (-(κ * ‖q.2‖)))
      (ν.prod volume) := (he.comp_snd ν).const_mul _
  have hm : Measurable fun q : Plane × Plane => c (q.1, q.1 + q.2) :=
    hc.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  refine hi.mono' hm.aestronglyMeasurable (.of_forall fun q => ?_)
  refine (hb q.1 (q.1 + q.2)).trans ?_
  rw [dist_self_add_right, mul_assoc, ← Real.exp_add,
    show κ + -(κ * ‖q.2‖) = -(κ * (‖q.2‖ - 1)) by ring]
  gcongr
  exact le_abs_self _

/-- The integrals over the products of the unit square with the squares of the grid have the sum
`∫ ∫_{[0,1)²} c(y, y+z) dy dz`, for a periodic function `c`. -/
private theorem hasSum_squares (hc : Measurable c) (hκ : 0 < κ)
    (hb : ∀ x x', |c (x, x')| ≤ C * Real.exp (-(κ * (dist x x' - 1))))
    (hp : ∀ (k : Fin 2 → ℤ) x x', c (x + latticePoint k, x' + latticePoint k) = c (x, x')) :
    HasSum (fun z : Fin 2 → ℤ => ∫ q, c q ∂((volume.restrict (openSquare 0 1)).prod
      (volume.restrict (openSquare (latticePoint z) 1))))
      (∫ z, ∫ y in unitCell, c (y, y + z)) := by
  have fc : IsFiniteMeasure ((volume : Measure Plane).restrict unitCell) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    refine lt_of_le_of_lt (measure_mono fun x hx => ?_)
      (measure_closedBall_lt_top (x := (0 : Plane)) (r := 2))
    exact mem_closedBall_zero_iff.2 (BgMean.norm_le_of_mem_unitCell hx)
  set ν := (volume : Measure Plane).restrict (openSquare 0 1) with hν
  have hsh := measurePreserving_prod_add ν (volume : Measure Plane)
  have h1 := integrable_shear hc hκ hb ν
  have h2 : Integrable c (ν.prod volume) :=
    (hsh.integrable_comp hc.aestronglyMeasurable).1 h1
  have h3 (z : Fin 2 → ℤ) : ν.prod (volume.restrict (openSquare (latticePoint z) 1)) =
      (volume.prod volume).restrict (openSquare 0 1 ×ˢ halfCell z) := by
    rw [Measure.restrict_congr_set (openSquare_ae_eq z), Measure.prod_restrict]
  have h4 : ν.prod volume =
      (volume.prod volume).restrict (⋃ z, openSquare (0 : Plane) 1 ×ˢ halfCell z) := by
    rw [← prod_iUnion, iUnion_halfCell, ← Measure.prod_restrict, Measure.restrict_univ]
  have h5 := hasSum_integral_iUnion (μ := volume.prod volume) (f := c)
    (s := fun z : Fin 2 → ℤ => openSquare (0 : Plane) 1 ×ˢ halfCell z)
    (fun z => (Norms.isOpen_openSquare 0 1).measurableSet.prod (measurableSet_halfCell z))
    (fun z z' h => disjoint_prod.2 (.inr (pairwise_disjoint_halfCell h)))
    (by rw [IntegrableOn, ← h4]; exact h2)
  rw [← h4] at h5
  simp only [h3]
  convert h5 using 1
  have h6 : ∫ q, c q ∂(ν.prod volume) = ∫ q, c (q.1, q.1 + q.2) ∂(ν.prod volume) := by
    have := integral_map (μ := ν.prod volume) (f := c) hsh.measurable.aemeasurable
      (by rw [hsh.map_eq]; exact hc.aestronglyMeasurable)
    rwa [hsh.map_eq] at this
  rw [h6, integral_prod _ h1, hν, setIntegral_openSquare (g := fun y => ∫ z, c (y, y + z))
    fun k y => by simp only [add_right_comm y (latticePoint k), hp]]
  exact (integral_integral_swap (f := fun y z => c (y, y + z))
    (integrable_shear hc hκ hb (volume.restrict unitCell))).symm

end kernel

/-- The second clause of `Flow.Observables`, §7.4. -/
theorem hasSum_cov (hL : Resolvent.Law.Stmt) (hM : Model.Measurable.Stmt.{0})
    (hP : Covariance.Pointwise.Stmt) {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ}
    (hμ : IsDriftLaw μ Q) (hη : 0 ≤ η) (hr : 0 < r) :
    HasSum (fun z : Fin 2 → ℤ =>
      cov[fun b : Drift => ∫ y in openSquare 0 1, η * resolventMean η b r b y 0,
        fun b : Drift => ∫ y in openSquare (latticePoint z) 1, η * resolventMean η b r b y 0; μ])
      (η ^ 2 * runningStrength μ η r) := by
  obtain ⟨C, κ, hκ, h⟩ := hP (η * r)
  have hm : Measurable fun q : Drift × Plane => resolventMean η q.1 r q.1 q.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.comp
      (measurable_mean hL hM hη hr)
  have hb (z : Plane) (b : Drift) :
      ∫⁻ y in openSquare z 1, ‖resolventMean η b r b y 0‖ₑ ≤ volume (openSquare (0 : Plane) 1) := by
    have h1 : volume (openSquare z 1) = volume (openSquare (0 : Plane) 1) := by
      have h2 (w : Plane) := Hoelder.volume_real_openSquare w zero_le_one
      rw [← ENNReal.toReal_eq_toReal_iff' (Spaces.volume_openSquare_ne_top _ _)
        (Spaces.volume_openSquare_ne_top _ _)]
      exact (h2 z).trans (h2 0).symm
    rw [← h1, ← one_mul (volume (openSquare z 1)), ← setLIntegral_const]
    refine lintegral_mono fun y => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      ((PiLp.norm_apply_le _ _).trans (norm_mean_le hL hη hr b y))
  have h1 := (hasSum_squares (c := fun q => cov[fun b : Drift => resolventMean η b r b q.1 0,
      fun b : Drift => resolventMean η b r b q.2 0; μ]) (C := C)
    (measurable_cov (f := fun b x => resolventMean η b r b x 0) hm)
    (div_pos hκ hr) (fun x x' => by
      have h2 := (h μ Q η r hμ hη hr le_rfl 0 0 x x').2.1
      rwa [mul_div_right_comm] at h2)
    fun k x x' => ((h μ Q η r hμ hη hr le_rfl 0 0 x x').2.2 k).2).mul_left (η ^ 2)
  refine h1.congr_fun fun z => ?_
  simp only [integral_const_mul, covariance_const_mul_left, covariance_const_mul_right]
  rw [cov_integral hm hm (Spaces.volume_openSquare_ne_top 0 1) (hb 0) (hb _)]
  ring

end PlanarDrift.FlowUnits
