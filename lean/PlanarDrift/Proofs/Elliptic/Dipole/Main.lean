module

public import PlanarDrift.Statements.Elliptic.SecondOrder
import PlanarDrift.Proofs.Elliptic.Dipole.Decay
import PlanarDrift.Proofs.Elliptic.Dipole.Kernel
import PlanarDrift.Proofs.Elliptic.SmallB.Periodic
import PlanarDrift.Proofs.Model.Drift.Mean

/-! Proof of `BC.Dipole.Stmt` (§7.9). The covariances vanish at distances greater than one,
and the kernel is bounded. The part of the mean field is `exists_kernel_periodic_le`, applied for
each point of the cell; it holds for every `r > 0`, without Fourier series. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Gradient

namespace PlanarDrift

namespace Dipole

variable {μ : Measure Drift} [IsProbabilityMeasure μ]

private theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb

/-- The components of the mean field. -/
private noncomputable def mean (μ : Measure Drift) (i : Fin 2) (x : Plane) : ℝ :=
  ∫ b : Drift, b x i ∂μ

private theorem measurable_coord {α : Type*} [MeasurableSpace α] {g : α → Plane}
    (hg : Measurable g) (i : Fin 2) : Measurable fun p : α × Drift => p.2 (g p.1) i :=
  (by fun_prop : Measurable fun v : Plane => v i).comp
    (Drift.measurable_value_comp measurable_snd (hg.comp measurable_fst))

private theorem measurable_mean (i : Fin 2) : Measurable (mean μ i) :=
  (measurable_coord measurable_id i).stronglyMeasurable.integral_prod_right'.measurable

private theorem abs_integral_le_one {f : Drift → ℝ} (h : ∀ b, |f b| ≤ 1) : |∫ b, f b ∂μ| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (.of_forall h : ∀ᵐ b ∂μ, ‖f b‖ ≤ 1)
  simpa using this

private theorem abs_mean_le (i : Fin 2) (x : Plane) : |mean μ i x| ≤ 1 :=
  abs_integral_le_one fun b => Drift.abs_coord_le b x i

private theorem mean_eq (i : Fin 2) (x : Plane) : mean μ i x = (∫ b : Drift, b x ∂μ) i := by
  have h : Integrable (fun b : Drift => b x) μ :=
    .of_bound (Drift.measurable_value_comp measurable_id measurable_const).aestronglyMeasurable 1
      (.of_forall fun b => b.norm_value_le x)
  exact (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integral_comp_comm h

/-- The covariance, as a function of the difference and the point. -/
private noncomputable def cv (μ : Measure Drift) (i j : Fin 2) (z y : Plane) : ℝ :=
  cov[fun b : Drift => b y i, fun b : Drift => b (y + z) j; μ]

private theorem cv_eq (i j : Fin 2) (z y : Plane) :
    cv μ i j z y = (∫ b : Drift, b y i * b (y + z) j ∂μ) - mean μ i y * mean μ j (y + z) := by
  have h (x : Plane) (k : Fin 2) : MemLp (fun b : Drift => b x k) 2 μ :=
    have hm : Measurable fun b : Drift => b x k :=
      (by fun_prop : Measurable fun v : Plane => v k).comp
        (Drift.measurable_value_comp measurable_id measurable_const)
    .of_bound hm.aestronglyMeasurable 1 (.of_forall fun b => Drift.abs_coord_le b x k)
  exact covariance_eq_sub (h y i) (h (y + z) j)

private theorem abs_product_le (i j : Fin 2) (z y : Plane) :
    |mean μ i y * mean μ j (y + z)| ≤ 1 :=
  abs_mul_le_one (abs_mean_le i y) (abs_mean_le j _)

private theorem abs_cv_le (i j : Fin 2) (z y : Plane) : |cv μ i j z y| ≤ 2 := by
  have h1 : |∫ b : Drift, b y i * b (y + z) j ∂μ| ≤ 1 := abs_integral_le_one fun b =>
    abs_mul_le_one (Drift.abs_coord_le b _ _) (Drift.abs_coord_le b _ _)
  rw [cv_eq]
  exact (abs_sub _ _).trans (by linarith [abs_product_le (μ := μ) i j z y])

private theorem measurable_product (i j : Fin 2) :
    Measurable fun q : Plane × Plane => mean μ i q.2 * mean μ j (q.2 + q.1) :=
  ((measurable_mean i).comp measurable_snd).mul
    ((measurable_mean j).comp (measurable_snd.add measurable_fst))

private theorem measurable_cv (i j : Fin 2) :
    Measurable fun q : Plane × Plane => cv μ i j q.1 q.2 := by
  simp only [cv_eq]
  exact ((measurable_coord measurable_snd i).mul (measurable_coord (measurable_snd.add
    measurable_fst) j)).stronglyMeasurable.integral_prod_right'.measurable.sub
      (measurable_product i j)

private theorem abs_cell_le {f : Plane → ℝ} {D : ℝ} (h : ∀ y, |f y| ≤ D) :
    |∫ y in unitCell, f y| ≤ D := by
  have := norm_integral_le_of_norm_le_const (μ := volume.restrict unitCell)
    (.of_forall h : ∀ᵐ y ∂(volume.restrict unitCell), ‖f y‖ ≤ D)
  simpa using this

private theorem driftCorrelation_eq (i j : Fin 2) (z : Plane) : driftCorrelation μ i j z =
    (∫ y in unitCell, cv μ i j z y) + ∫ y in unitCell, mean μ i y * mean μ j (y + z) := by
  have h : Measurable fun y : Plane => (z, y) := measurable_const.prodMk measurable_id
  have i1 : Integrable (fun y => cv μ i j z y) (volume.restrict unitCell) :=
    .of_bound ((measurable_cv i j).comp h).aestronglyMeasurable 2
      (.of_forall fun y => abs_cv_le i j z y)
  have i2 : Integrable (fun y => mean μ i y * mean μ j (y + z)) (volume.restrict unitCell) :=
    .of_bound ((measurable_product i j).comp h).aestronglyMeasurable 1
      (.of_forall fun y => abs_product_le i j z y)
  rw [← integral_add i1 i2]
  unfold driftCorrelation
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [cv_eq]
  ring

private theorem integrable_kernel_mul (i j : Fin 2) {F : Plane → ℝ} {D : ℝ} (hF : Measurable F)
    (hD : ∀ z, |F z| ≤ D) (r : ℝ) : Integrable fun z => kernel i j z * F (r • z) :=
  (integrable_kernel i j).mul_bdd (c := D)
    (hF.comp (by fun_prop : Measurable fun z : Plane => r • z)).aestronglyMeasurable
    (.of_forall fun z => hD _)

/-- The part of the covariances. -/
private theorem cov_part {Q : ℝ} (hμ : IsDriftLaw μ Q) {C : ℝ} (hC : 0 < C) {i j : Fin 2}
    (h : ∀ᵐ z, |kernel i j z| ≤ C) {r : ℝ} (hr : 0 < r) :
    |∫ z, kernel i j z * ∫ y in unitCell, cv μ i j (r • z) y| ≤
      C * 2 * volume.real (Metric.closedBall (0 : Plane) 1) * (r ^ 2)⁻¹ := by
  set I : Plane → ℝ := (Metric.closedBall (0 : Plane) 1).indicator fun _ => 1 with hI
  have hI0 : ∫ z, I z = volume.real (Metric.closedBall (0 : Plane) 1) :=
    integral_indicator_one Metric.isClosed_closedBall.measurableSet
  have hIi : Integrable I := (integrable_indicator_iff
    Metric.isClosed_closedBall.measurableSet).2 (integrableOn_const measure_closedBall_lt_top.ne)
  have h1 := integral_dilate I 0 hr
  simp only [zero_add] at h1
  have hb (z : Plane) : |∫ y in unitCell, cv μ i j z y| ≤ 2 * I z := by
    by_cases hz : z ∈ Metric.closedBall (0 : Plane) 1
    · rw [hI, indicator_of_mem hz, mul_one]
      exact abs_cell_le fun y => abs_cv_le i j z y
    · have h0 (y : Plane) : cv μ i j z y = 0 := by
        refine (Drift.Mean.proof μ Q hμ).2.2.1 i j y (y + z) ?_
        rw [dist_self_add_right]
        simpa using hz
      simp [h0, hI, indicator_of_notMem hz]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hIi.comp_smul hr.ne').const_mul (C * 2))
    (h.mono fun z hz => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul hz (hb _) (abs_nonneg _) hC.le
  · rw [integral_const_mul, h1, hI0]
    ring

/-- The part of the mean field. -/
private theorem mean_part {Q : ℝ} (hμ : IsDriftLaw μ Q) {C : ℝ} {i j : Fin 2}
    (hC : ∀ f : Plane → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      (∀ x (n : Fin 2 → ℤ), f (x + latticePoint n) = f x) → ∫ x in unitCell, f x = 0 →
      ∀ (y : Plane) (r : ℝ), 0 < r → |∫ z, kernel i j z * f (y + r • z)| ≤ C * (r ^ 2)⁻¹)
    {r : ℝ} (hr : 0 < r) :
    |∫ z, kernel i j z * ∫ y in unitCell, mean μ i y * mean μ j (y + r • z)| ≤
      C * (r ^ 2)⁻¹ := by
  obtain ⟨p1, p2, _⟩ := Drift.Mean.proof μ Q hμ
  obtain ⟨g, g1, g2, g3, g4⟩ := SmallB.exists_periodic (measurable_mean (μ := μ) j) (abs_mean_le j)
    fun k => (p1 k).mono fun x hx => by rw [mean_eq, mean_eq, hx]
  have g5 : ∫ x in unitCell, g x = 0 := by
    have hi : Integrable (fun x => ∫ b : Drift, b x ∂μ) (volume.restrict unitCell) := by
      refine .of_bound ((Drift.measurable_value_comp measurable_snd
        measurable_fst).stronglyMeasurable.integral_prod_right').aestronglyMeasurable 1
        (.of_forall fun x => ?_)
      have := norm_integral_le_of_norm_le_const (μ := μ)
        (.of_forall fun b : Drift => b.norm_value_le x)
      simpa using this
    have h := (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).integral_comp_comm hi
    rw [p2, map_zero] at h
    rw [integral_congr_ae (ae_restrict_of_ae g4), ← h]
    exact integral_congr_ae (.of_forall fun x => mean_eq j x)
  have e0 (y : Plane) : ∫ z, kernel i j z * mean μ j (y + r • z) =
      ∫ z, kernel i j z * g (y + r • z) := by
    have h1 : ∀ᵐ z : Plane, g (y + z) = mean μ j (y + z) :=
      (measurePreserving_add_left volume y).quasiMeasurePreserving.ae g4
    have h2 := (Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hr.ne').ae h1
    exact integral_congr_ae (h2.mono fun z hz => by simp only [hz])
  have i1 : Integrable (fun q : Plane × Plane =>
      kernel i j q.1 * (mean μ i q.2 * mean μ j (q.2 + r • q.1)))
      (volume.prod (volume.restrict unitCell)) := by
    refine ((integrable_kernel i j).comp_fst (volume.restrict unitCell)).mul_bdd (c := 1) ?_
      (.of_forall fun q => abs_product_le i j _ _)
    exact ((measurable_product i j).comp (by fun_prop :
      Measurable fun q : Plane × Plane => (r • q.1, q.2))).aestronglyMeasurable
  have e1 : ∫ z, kernel i j z * ∫ y in unitCell, mean μ i y * mean μ j (y + r • z) =
      ∫ y in unitCell, mean μ i y * ∫ z, kernel i j z * g (y + r • z) := by
    simp only [← integral_const_mul, ← e0]
    rw [integral_integral_swap i1]
    exact integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun z => by
      simp only; ring))
  rw [e1]
  refine abs_cell_le fun y => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_mean_le i y)).trans (hC g g1 g2 g3 g5 y r hr)

end Dipole

open Dipole in
/-- `BC.Dipole` (§7.9). -/
theorem BC.Dipole.proof : BC.Dipole.Stmt := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_kernel_le
  obtain ⟨C₂, _, h2⟩ := exists_kernel_periodic_le
  set A := C₁ * 2 * volume.real (Metric.closedBall (0 : Plane) 1) + C₂ with hA
  refine ⟨4 * A, fun μ _ Q r hμ hr => ?_⟩
  have key (i j : Fin 2) :
      |∫ z, (∇ (yukawa 1) (-z)) i * z j * driftCorrelation μ i j (r • z)| ≤ A * (r ^ 2)⁻¹ := by
    have e : ∫ z, (∇ (yukawa 1) (-z)) i * z j * driftCorrelation μ i j (r • z) =
        (∫ z, kernel i j z * ∫ y in unitCell, cv μ i j (r • z) y) +
          ∫ z, kernel i j z * ∫ y in unitCell, mean μ i y * mean μ j (y + r • z) := by
      rw [← integral_add
        (integrable_kernel_mul i j (F := fun w => ∫ y in unitCell, cv μ i j w y) (D := 2)
          (measurable_cv i j).stronglyMeasurable.integral_prod_right'.measurable
          (fun z => abs_cell_le fun y => abs_cv_le i j z y) r)
        (integrable_kernel_mul i j
          (F := fun w => ∫ y in unitCell, mean μ i y * mean μ j (y + w)) (D := 1)
          (measurable_product i j).stronglyMeasurable.integral_prod_right'.measurable
          (fun z => abs_cell_le fun y => abs_product_le i j z y) r)]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [driftCorrelation_eq, kernel]
      ring
    rw [e, hA, add_mul]
    exact (abs_add_le _ _).trans
      (add_le_add (cov_part hμ hC₁ (h1 i j) hr) (mean_part hμ (h2 i j) hr))
  unfold dipole
  simp only [Fin.sum_univ_two]
  have a := abs_le.1 (key 0 0)
  have b := abs_le.1 (key 0 1)
  have c := abs_le.1 (key 1 0)
  have d := abs_le.1 (key 1 1)
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]

end PlanarDrift
