module

public import Mathlib.Probability.Kernel.WithDensity
public import PlanarDrift.Proofs.Model.KilledB.Basic
public import PlanarDrift.Proofs.Model.KilledB.Order
public import PlanarDrift.Proofs.Model.Resolvent.Kernel
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Statements.Model.Continuity

/-! For `Residual.CovTail`, §11.4: the means `𝖯_r f` and `𝖯_r^U f` of a function `f` with
`|f(y)| ≤ K e^{-|y/r-a|/4}`. The particle which starts at `x` either leaves the disk of radius `n r`
about `x`, or it ends where `f` is small. The functions may depend on the drift. -/

public section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace PlanarDrift.CovTail

open KilledB

variable {η r : ℝ}

/-! ### Measurability -/

/-- The killed laws as a kernel. -/
private lemma exists_kernel (hM : Model.Measurable.Stmt.{0}) (hr : 0 < r) {U : Set Plane}
    (hU : IsOpen U) : ∃ κ : Kernel (Drift × Plane) Plane, IsFiniteKernel κ ∧
      ∀ q, κ q = killedLaw U η q.1 r q.2 := by
  have hm := (hM Drift (fun b => b) η (r ^ 2)⁻¹ Drift.measurable_value
    fun b x => b.norm_value_le x).2 U hU (.inl (by positivity))
  have hm2 : Measurable (Function.uncurry fun (q : Drift × Plane) (y : Plane) =>
      ENNReal.ofReal (r ^ 2)⁻¹ * killedDensity U η q.1 (r ^ 2)⁻¹ q.2 y) :=
    (hm.comp (by fun_prop : Measurable fun p : (Drift × Plane) × Plane =>
      (p.1.1, p.1.2, p.2))).const_mul _
  have he (q : Drift × Plane) : Kernel.withDensity (Kernel.const (Drift × Plane) volume)
      (fun (q : Drift × Plane) (y : Plane) =>
        ENNReal.ofReal (r ^ 2)⁻¹ * killedDensity U η q.1 (r ^ 2)⁻¹ q.2 y) q =
      killedLaw U η q.1 r q.2 := by
    rw [Kernel.withDensity_apply _ hm2, Kernel.const_apply, killedLaw, killedGreen,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    rfl
  refine ⟨_, ⟨1, ENNReal.one_lt_top, fun q => ?_⟩, he⟩
  rw [he]
  have := isProbabilityMeasure_resolventLaw (η := η) Resolvent.Law.proof hr
    q.1.measurable_coe q.1.norm_value_le q.2
  exact (killedLaw_le_resolventLaw U r q.2 univ).trans_eq measure_univ

/-- `𝖯_r^U f(x)` is measurable jointly in the drift and the point, if `f` is. -/
lemma measurable_killedMean (hM : Model.Measurable.Stmt.{0}) (hr : 0 < r) {U : Set Plane}
    (hU : IsOpen U) {f : Drift → Plane → ℝ}
    (hf : Measurable fun q : Drift × Plane => f q.1 q.2) :
    Measurable fun q : Drift × Plane => killedMean U η q.1 r (f q.1) q.2 := by
  obtain ⟨κ, h1, h2⟩ := exists_kernel (η := η) hM hr hU
  simp only [killedMean, ← h2]
  have h3 : Measurable (Function.uncurry fun (q : Drift × Plane) (y : Plane) => f q.1 y) :=
    hf.comp (by fun_prop : Measurable fun p : (Drift × Plane) × Plane => (p.1.1, p.2))
  exact (h3.stronglyMeasurable.integral_kernel_prod_right (κ := κ)).measurable

/-! ### Bounds for one realization -/

section pointwise

private lemma measurable_abs_comp {f : Plane → ℝ} (hf : Measurable f) :
    Measurable fun y => |f y| := continuous_abs.measurable.comp hf

variable (hS : Killed.Solves.Stmt) (hO : Killed.Order.Stmt) (hr : 0 < r) (b : Drift)
  {f : Plane → ℝ} (hf : Measurable f) {K : ℝ} {a : Plane}
  (hK : ∀ y, |f y| ≤ K * Real.exp (-(1 / 4 * ‖r⁻¹ • y - a‖)))

include hO hr in
lemma killedMean_univ (f : Plane → ℝ) (x : Plane) :
    killedMean univ η b r f x = resolventMean η b r f x := by
  rw [killedMean, (hO univ univ η r b isOpen_univ isOpen_univ subset_rfl hr b.measurable_coe
    b.norm_value_le).1 x, resolventMean]

include hK in
lemma const_nonneg : 0 ≤ K := by
  have h := (abs_nonneg _).trans (hK 0)
  exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)

include hK in
lemma abs_le_const (y : Plane) : |f y| ≤ K :=
  (hK y).trans (mul_le_of_le_one_right (const_nonneg hK)
    (Real.exp_le_one_iff.2 (by simp only [Left.neg_nonpos_iff]; positivity)))

include hr hf hK in
/-- `|𝖯_r^U f| ≤ 𝖯_r |f| ≤ K`. -/
lemma abs_killedMean_le (U : Set Plane) (x : Plane) :
    |killedMean U η b r f x| ≤ resolventMean η b r (fun y => |f y|) x := by
  have := isProbabilityMeasure_resolventLaw (η := η) Resolvent.Law.proof hr
    b.measurable_coe b.norm_value_le x
  rw [killedMean, resolventMean]
  exact abs_integral_le_integral_abs.trans (integral_mono_measure
    (killedLaw_le_resolventLaw U r x) (.of_forall fun _ => abs_nonneg _)
    (Integrable.of_bound (measurable_abs_comp hf).aestronglyMeasurable K
      (.of_forall fun y => by rw [Real.norm_eq_abs, abs_abs]; exact abs_le_const hK y)))

include hr hf hK in
lemma resolventMean_abs_le (x : Plane) : resolventMean η b r (fun y => |f y|) x ≤ K := by
  have := isProbabilityMeasure_resolventLaw (η := η) Resolvent.Law.proof hr
    b.measurable_coe b.norm_value_le x
  rw [resolventMean]
  refine (integral_mono (Integrable.of_bound (measurable_abs_comp hf).aestronglyMeasurable K
      (.of_forall fun y => by rw [Real.norm_eq_abs, abs_abs]; exact abs_le_const hK y))
    (integrable_const K) fun y => abs_le_const hK y).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

include hS hO hr hf hK in
/-- The particle leaves the disk, or it ends where `f` is small. -/
lemma resolventMean_abs_le_exit (x : Plane) (n : ℝ) :
    resolventMean η b r (fun y => |f y|) x ≤
      K * (exitProb (ball x (n * r)) η b r x +
        Real.exp (-(1 / 4 * (‖r⁻¹ • x - a‖ - n)))) := by
  set U := ball x (n * r) with hU
  have hUo : IsOpen U := isOpen_ball
  have hK0 := const_nonneg hK
  have h1 := (hO U univ η r b hUo isOpen_univ (subset_univ _) hr b.measurable_coe
    b.norm_value_le).2.2.1 (fun y => |f y|) K (measurable_abs_comp hf).aestronglyMeasurable
    (.of_forall fun y => by rw [abs_abs]; exact abs_le_const hK y) x
  rw [killedMean_univ hO hr] at h1
  have hle := killedLaw_le_resolventLaw (η := η) (b := b) U r x
  have hP := isProbabilityMeasure_resolventLaw (η := η) Resolvent.Law.proof hr
    b.measurable_coe b.norm_value_le x
  have hfin : IsFiniteMeasure (killedLaw U η b r x) := isFiniteMeasure_of_le _ hle
  set t := Real.exp (-(1 / 4 * (‖r⁻¹ • x - a‖ - n))) with ht
  have h0 : killedLaw U η b r x Uᶜ = 0 := by
    rw [killedLaw, Measure.smul_apply, killedGreen_compl hS hUo (.inl (by positivity))
      b.measurable_coe b.norm_value_le x, smul_zero]
  have hae : ∀ᵐ y ∂killedLaw U η b r x, |f y| ≤ K * t := by
    have h2 : ∀ᵐ y ∂killedLaw U η b r x, y ∈ U := by
      rw [ae_iff]; exact h0
    filter_upwards [h2] with y hy
    refine (hK y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0)
    have h3 : ‖r⁻¹ • x - r⁻¹ • y‖ ≤ n := by
      rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr,
        ← dist_eq_norm, dist_comm, mul_comm]
      exact (mem_ball.1 hy).le
    have h4 : ‖r⁻¹ • x - a‖ ≤ ‖r⁻¹ • x - r⁻¹ • y‖ + ‖r⁻¹ • y - a‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  have h5 : killedMean U η b r (fun y => |f y|) x ≤ K * t := by
    rw [killedMean]
    refine (integral_mono_ae (Integrable.of_bound (measurable_abs_comp hf).aestronglyMeasurable K
      (.of_forall fun y => by rw [Real.norm_eq_abs, abs_abs]; exact abs_le_const hK y))
      (integrable_const (K * t)) hae).trans ?_
    rw [integral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity)
      (killedLaw_real_le_one Resolvent.Law.proof hr b.measurable_coe b.norm_value_le U x univ)
  have h6 := (le_abs_self _).trans h1
  rw [mul_add]
  linarith

include hO hr hf hK in
/-- The cost of the restriction to paths which stay in `U`. -/
lemma abs_mean_sub_le {U : Set Plane} (hU : IsOpen U) (x : Plane) :
    |resolventMean η b r f x - killedMean U η b r f x| ≤
        2 * resolventMean η b r (fun y => |f y|) x ∧
      ∀ n : ℝ, ball x (n * r) ⊆ U → |resolventMean η b r f x - killedMean U η b r f x| ≤
        K * exitProb (ball x (n * r)) η b r x := by
  constructor
  · have h1 := abs_killedMean_le (η := η) hr b hf hK univ x
    rw [killedMean_univ hO hr] at h1
    refine (abs_sub _ _).trans ?_
    linarith [abs_killedMean_le (η := η) hr b hf hK U x]
  · intro n hn
    have h1 := (hO U univ η r b hU isOpen_univ (subset_univ _) hr b.measurable_coe
      b.norm_value_le).2.2.1 f K hf.aestronglyMeasurable (.of_forall (abs_le_const hK)) x
    rw [killedMean_univ hO hr] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (const_nonneg hK))
    exact ((hO _ U η r b isOpen_ball hU hn hr b.measurable_coe b.norm_value_le).2.1 x).2.2.1

end pointwise

end PlanarDrift.CovTail
