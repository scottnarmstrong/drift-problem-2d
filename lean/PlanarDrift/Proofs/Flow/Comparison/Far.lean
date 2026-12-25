module

public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Proofs.Flow.Comparison.Cov
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Model.SetupResolvent
public import PlanarDrift.Statements.Flow.Comparison
public import PlanarDrift.Statements.Flow.Escape
public import PlanarDrift.Statements.Model.Continuity

/-! `Flow.Far.Stmt`, the first part of (7.31), §7.7: the displacements in a cell depend on
the drift at a distance `d` only through a term of order `e^{-cd/K²}`, by the moments and the
probability of an escape; then (P2). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowComparison

variable {a K : ℝ} {i : Fin 2}

/-- The displacement in a cell, for a kernel in place of the resolvent. -/
@[expose] noncomputable def cellDisp (m : Drift → Plane → Measure Plane) (i : Fin 2) (z : Plane)
    (b : Drift) : ℝ :=
  ∫ x in openSquare z 1, ∫ y, (x i - y i) ∂(m b x)

/-- Kernels with a measurable density are measurable. -/
theorem measurable_kernel {k : Drift × Plane × Plane → ℝ≥0∞} (hk : Measurable k) (c : ℝ≥0∞)
    {m : Drift → Plane → Measure Plane}
    (hm : ∀ b x, m b x = c • volume.withDensity fun y => k (b, x, y)) :
    Measurable fun q : Drift × Plane => m q.1 q.2 := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [hm, Measure.smul_apply, withDensity_apply _ hs, smul_eq_mul]
  refine Measurable.const_mul ?_ _
  have h4 : Measurable fun p : (Drift × Plane) × Plane => (p.1.1, p.1.2, p.2) := by fun_prop
  have h5 := hk.comp h4
  simp only [Function.comp_def] at h5
  exact h5.lintegral_prod_right'

theorem measurable_cellDisp {m : Drift → Plane → Measure Plane}
    (hm : Measurable fun q : Drift × Plane => m q.1 q.2) (h1 : ∀ b x, m b x univ ≤ 1) (i : Fin 2)
    (z : Plane) : Measurable (cellDisp m i z) := by
  let κ : Kernel (Drift × Plane) Plane := ⟨_, hm⟩
  have : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun q => h1 q.1 q.2⟩
  have hc : Measurable fun v : Plane => v i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have h2 : Measurable fun p : (Drift × Plane) × Plane => p.1.2 i - p.2 i :=
    (hc.comp (measurable_snd.comp measurable_fst)).sub (hc.comp measurable_snd)
  have h3 := h2.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  exact (h3.integral_prod_right' (ν := volume.restrict (openSquare z 1))).measurable

/-- The inner integral is measurable in the starting point. -/
theorem measurable_disp {m : Drift → Plane → Measure Plane}
    (hm : Measurable fun q : Drift × Plane => m q.1 q.2) (h1 : ∀ b x, m b x univ ≤ 1) (i : Fin 2)
    (b : Drift) : Measurable fun x : Plane => ∫ y, (x i - y i) ∂(m b x) := by
  let κ : Kernel (Drift × Plane) Plane := ⟨_, hm⟩
  have : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun q => h1 q.1 q.2⟩
  have hc : Measurable fun v : Plane => v i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have h2 : Measurable fun p : (Drift × Plane) × Plane => p.1.2 i - p.2 i :=
    (hc.comp (measurable_snd.comp measurable_fst)).sub (hc.comp measurable_snd)
  have h3 := h2.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  exact h3.measurable.comp (measurable_prodMk_left (x := b))

theorem enorm_coord_sub_le (x y : Plane) (i : Fin 2) : ‖x i - y i‖ₑ ≤ ‖y - x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev y x]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (x - y) i)

/-- An integral over a cell is at most a bound of the integrand. -/
theorem enorm_cell_le {f : Plane → ℝ} {F : ℝ≥0∞} {z : Plane}
    (h : ∀ x ∈ openSquare z 1, ‖f x‖ₑ ≤ F) : ‖∫ x in openSquare z 1, f x‖ₑ ≤ F := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine (setLIntegral_mono' (Norms.isOpen_openSquare z 1).measurableSet h).trans ?_
  rw [setLIntegral_const, Norms.volume_openSquare z zero_le_one]
  simp

/-- The integral of the displacement for the part of a law outside a smaller one. -/
theorem enorm_disp_sub_le {P P' : Measure Plane} [IsFiniteMeasure P] (h : P' ≤ P) (x : Plane)
    (hP : Integrable (fun y : Plane => x i - y i) P) :
    ‖(∫ y, (x i - y i) ∂P) - ∫ y, (x i - y i) ∂P'‖ₑ ^ 2 ≤
      (∫⁻ y, ‖y - x‖ₑ ^ 2 ∂P) * (P univ - P' univ) := by
  have : IsFiniteMeasure P' := isFiniteMeasure_of_le P h
  have e : P' + (P - P') = P := by rw [add_comm]; exact Measure.sub_add_cancel_of_le h
  have hle : P - P' ≤ P := Measure.sub_le
  have hi' := hP.mono_measure h
  have hi := hP.mono_measure hle
  have e1 : (∫ y, (x i - y i) ∂P) - ∫ y, (x i - y i) ∂P' = ∫ y, (x i - y i) ∂(P - P') := by
    have := integral_add_measure hi' hi
    rw [e] at this
    rw [this]; ring
  have e2 : (P - P') univ = P univ - P' univ := Measure.sub_apply .univ h
  rw [e1, ← e2]
  have hm : AEMeasurable (fun y : Plane => ‖y - x‖ₑ) (P - P') := by fun_prop
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (P - P') Real.HolderConjugate.two_two hm
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have h2 : ‖∫ y, (x i - y i) ∂(P - P')‖ₑ ≤ (∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(P - P')) ^ (1 / 2 : ℝ) *
      ((P - P') univ) ^ (1 / 2 : ℝ) := by
    refine (enorm_integral_le_lintegral_enorm _).trans
      ((lintegral_mono fun y => enorm_coord_sub_le x y i).trans ?_)
    simpa using h1
  calc _ ≤ ((∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(P - P')) ^ (1 / 2 : ℝ) * ((P - P') univ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = (∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(P - P')) * (P - P') univ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num
    _ ≤ _ := by gcongr

theorem mul_le_add_sq (x y : ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    x * y ≤ ENNReal.ofReal t * x ^ 2 + ENNReal.ofReal t⁻¹ * y ^ 2 := by
  have ht' : ENNReal.ofReal t ≠ 0 := by simpa using ht
  have ht'' : ENNReal.ofReal t⁻¹ ≠ 0 := by simpa using ht
  rcases eq_or_ne x ∞ with rfl | hx
  · simp [ht']
  rcases eq_or_ne y ∞ with rfl | hy
  · simp [ht'']
  lift x to NNReal using hx
  lift y to NNReal using hy
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by simp),
    ← ENNReal.ofReal_pow (by simp), ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_mul ht.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := sq_nonneg (√t * x - (√t)⁻¹ * y)
  have h2 : √t ^ 2 = t := Real.sq_sqrt ht.le
  have h3 : √t ≠ 0 := by positivity
  have h4 : (√t * x - (√t)⁻¹ * y) ^ 2 = t * x ^ 2 + t⁻¹ * y ^ 2 - 2 * (x * y) := by
    rw [← h2]; field_simp; rw [Real.sqrt_sq (by positivity)]; ring
  have h5 : (0 : ℝ) ≤ x * y := by positivity
  linarith

end PlanarDrift.FlowComparison

end
