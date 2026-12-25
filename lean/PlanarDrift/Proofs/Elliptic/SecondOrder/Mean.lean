module

public import PlanarDrift.Proofs.Elliptic.SecondOrder.Correlation
public import PlanarDrift.Proofs.Elliptic.SecondOrder.Double
import PlanarDrift.Proofs.Model.Resolvent.Base
import PlanarDrift.Proofs.Bg.Mean.Cells
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Tools for `BC.SecondOrder` (§7.9): the mean over the drift and the cell of the part of
second order is `dipole μ r`. The contribution of `w` vanishes since `G_r` is even, and the integral
of `G_r` is one. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.SecondOrder

open SmallA

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {Q r : ℝ}

theorem integral_smoothing_mul_coord (r : ℝ) (j : Fin 2) :
    ∫ w : Plane, smoothing r w * w j = 0 := by
  have h := integral_neg_eq_self (fun w : Plane => smoothing r w * w j) volume
  have h1 (w : Plane) : smoothing r (-w) * (-w) j = -(smoothing r w * w j) := by
    simp only [smoothing, Kernels.yukawa_neg, PiLp.neg_apply, mul_neg]
  simp only [h1, integral_neg] at h
  linarith

theorem measurable_gradient_coord (θ : ℝ) (i : Fin 2) :
    Measurable fun z : Plane => ∇ (yukawa θ) z i :=
  (by fun_prop : Measurable fun v : Plane => v i).comp (Res.measurable_gradient_yukawa θ)

theorem measurable_correlation_neg (i j : Fin 2) :
    Measurable fun z : Plane => driftCorrelation μ i j (-z) :=
  (measurable_driftCorrelation (μ := μ) i j).comp measurable_neg

omit [IsProbabilityMeasure μ] in
/-- The change to units of `r` in the integral over `z`. -/
theorem integral_unit_dipole (hr : 0 < r) (i j : Fin 2) :
    ∫ z : Plane, (r ^ 2)⁻¹ * (∇ (yukawa (r ^ 2)⁻¹) z i * -z j * driftCorrelation μ i j (-z)) =
      ∫ z, (∇ (yukawa 1) (-z)) i * z j * driftCorrelation μ i j (r • z) := by
  have h1 := integral_unit r fun u : Plane =>
    (r ^ 2)⁻¹ * ((∇ (yukawa 1) (-u)) i * u j * driftCorrelation μ i j (r • u))
  rw [integral_const_mul (r ^ 2)⁻¹ fun u : Plane =>
    (∇ (yukawa 1) (-u)) i * u j * driftCorrelation μ i j (r • u), smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity)] at h1
  rw [← h1, ← integral_neg_eq_self _ volume]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [gradient_yukawa_unit hr, neg_neg, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    smul_neg, smul_inv_smul₀ hr.ne']
  ring

/-- One entry of the matrices in the integral over `w` and `z`. -/
noncomputable def entry (μ : Measure Drift) (r : ℝ) (i j : Fin 2) (q : Plane × Plane) : ℝ :=
  smoothing r q.1 * ((r ^ 2)⁻¹ *
    (∇ (yukawa (r ^ 2)⁻¹) q.2 i * (-q.1 j - q.2 j) * driftCorrelation μ i j (-q.2)))

theorem entry_facts (hr : 0 < r) (i j : Fin 2) : Integrable (entry μ r i j) ∧
    ∫ q, entry μ r i j q = ∫ z, (∇ (yukawa 1) (-z)) i * z j * driftCorrelation μ i j (r • z) := by
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  obtain ⟨_, _, h⟩ := exists_moments
  obtain ⟨m1, m2, -⟩ := h r hr
  have hc : Measurable fun w : Plane => w j := by fun_prop
  have hS (z : Plane) : |driftCorrelation μ i j (-z)| ≤ 1 := abs_driftCorrelation_le i j _
  have hB : Integrable fun z : Plane =>
      (r ^ 2)⁻¹ * (∇ (yukawa (r ^ 2)⁻¹) z i * driftCorrelation μ i j (-z)) := by
    refine Integrable.const_mul ((Kernels.integrable_gradient_yukawa hθ).norm.mono'
      ((measurable_gradient_coord _ i).mul (measurable_correlation_neg i j)).aestronglyMeasurable
      (.of_forall fun z => ?_)) _
    simp only [Pi.mul_apply]
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hS z)).trans (Hoelder.abs_apply_le_norm _ i)
  have hA : Integrable fun w : Plane => smoothing r w * w j := by
    refine m1.mono' ((measurable_smoothing r).mul hc).aestronglyMeasurable
      (.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (smoothing_nonneg r _), mul_comm]
    exact mul_le_mul_of_nonneg_right (Hoelder.abs_apply_le_norm w j) (smoothing_nonneg r _)
  have hD : Integrable fun z : Plane =>
      (r ^ 2)⁻¹ * (∇ (yukawa (r ^ 2)⁻¹) z i * -z j * driftCorrelation μ i j (-z)) := by
    refine Integrable.const_mul (m2.mono' (((measurable_gradient_coord _ i).mul hc.neg).mul
      (measurable_correlation_neg i j)).aestronglyMeasurable (.of_forall fun z => ?_)) _
    simp only [Pi.mul_apply, Pi.neg_apply]
    rw [norm_mul, norm_mul, norm_neg]
    refine (mul_le_of_le_one_right (by positivity) (hS z)).trans ?_
    rw [mul_comm]
    exact mul_le_mul (Hoelder.abs_apply_le_norm z j) (Hoelder.abs_apply_le_norm _ i)
        (norm_nonneg _) (norm_nonneg _)
  have e : entry μ r i j = fun q => smoothing r q.1 * ((r ^ 2)⁻¹ *
      (∇ (yukawa (r ^ 2)⁻¹) q.2 i * -q.2 j * driftCorrelation μ i j (-q.2))) -
      smoothing r q.1 * q.1 j *
        ((r ^ 2)⁻¹ * (∇ (yukawa (r ^ 2)⁻¹) q.2 i * driftCorrelation μ i j (-q.2))) := by
    funext q
    rw [entry]
    ring
  have i1 := (integrable_smoothing hr).mul_prod hD
  have i2 := hA.mul_prod hB
  rw [e]
  refine ⟨i1.sub i2, ?_⟩
  rw [Measure.volume_eq_prod, integral_sub i1 i2]
  rw [integral_prod_mul (smoothing r) fun z : Plane =>
      (r ^ 2)⁻¹ * (∇ (yukawa (r ^ 2)⁻¹) z i * -z j * driftCorrelation μ i j (-z)),
    integral_prod_mul (fun w : Plane => smoothing r w * w j) fun z : Plane =>
      (r ^ 2)⁻¹ * (∇ (yukawa (r ^ 2)⁻¹) z i * driftCorrelation μ i j (-z)),
    integral_smoothing_mul_coord, integral_smoothing hr, integral_unit_dipole hr]
  ring

/-- The part of second order, a function of the drift and the starting point. -/
noncomputable def quadPart (r : ℝ) (p : Drift × Plane) : ℝ :=
  double r p.1 (fun y => ⟪p.1 y, y - p.2⟫) p.2

theorem quadPart_def (r : ℝ) (p : Drift × Plane) :
    quadPart r p = double r p.1 (fun y => ⟪p.1 y, y - p.2⟫) p.2 := by rw [quadPart]

/-- The integrand of `quadPart`. -/
noncomputable def quadKer (r : ℝ) (p : Drift × Plane) (q : Plane × Plane) : ℝ :=
  smoothing r q.1 * ((r ^ 2)⁻¹ * (⟪p.1 (p.2 - q.1), ∇ (yukawa (r ^ 2)⁻¹) q.2⟫ *
    ⟪p.1 (p.2 - q.1 - q.2), p.2 - q.1 - q.2 - p.2⟫))

theorem quadPart_eq (r : ℝ) (p : Drift × Plane) : quadPart r p = ∫ q, quadKer r p q := by
  rw [quadPart, double_def]
  simp only [quadKer]

theorem quadKer_eq (r : ℝ) (p : Drift × Plane) (q : Plane × Plane) : quadKer r p q =
    ∑ i, ∑ j, smoothing r q.1 * ((r ^ 2)⁻¹ *
      (∇ (yukawa (r ^ 2)⁻¹) q.2 i * (-q.1 j - q.2 j))) *
        (p.1 (p.2 - q.1) i * p.1 (p.2 - q.1 - q.2) j) := by
  have h (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [quadKer, h, h]
  simp only [Fin.sum_univ_two, PiLp.sub_apply]
  ring

theorem integrable_quadKer (hr : 0 < r) :
    Integrable (Function.uncurry (quadKer r))
      ((μ.prod (volume.restrict unitCell)).prod volume) := by
  have g1 : Measurable fun a : (Drift × Plane) × (Plane × Plane) => a.1.2 - a.2.1 :=
    measurable_fst.snd.sub measurable_snd.fst
  have g2 : Measurable fun a : (Drift × Plane) × (Plane × Plane) => a.1.2 - a.2.1 - a.2.2 :=
    g1.sub measurable_snd.snd
  have v1 := Drift.measurable_value_comp (measurable_fst.fst : Measurable
    fun a : (Drift × Plane) × (Plane × Plane) => a.1.1) g1
  have v2 := Drift.measurable_value_comp (measurable_fst.fst : Measurable
    fun a : (Drift × Plane) × (Plane × Plane) => a.1.1) g2
  have k1 : Measurable fun a : (Drift × Plane) × (Plane × Plane) =>
      ∇ (yukawa (r ^ 2)⁻¹) a.2.2 := (Res.measurable_gradient_yukawa _).comp measurable_snd.snd
  have k2 : Measurable fun a : (Drift × Plane) × (Plane × Plane) => smoothing r a.2.1 :=
    (measurable_smoothing r).comp measurable_snd.fst
  have hm : Measurable (Function.uncurry (quadKer r)) :=
    k2.mul (((v1.inner k1).mul (v2.inner (g2.sub measurable_fst.snd))).const_mul _)
  refine ((integrable_weight hr).comp_snd (μ.prod (volume.restrict unitCell))).mono'
    hm.aestronglyMeasurable (.of_forall fun a => ?_)
  exact abs_integrand_le (b := a.1.1) (f := fun y => ⟪a.1.1 y, y - a.1.2⟫) (x := a.1.2)
    (Drift.norm_value_le _) (fun y => (abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Drift.norm_value_le _ _))) a.2

/-- The mean of the integrand, §7.9. -/
theorem integral_quadKer (hμ : IsDriftLaw μ Q) (r : ℝ) (q : Plane × Plane) :
    ∫ p, quadKer r p q ∂(μ.prod (volume.restrict unitCell)) = ∑ i, ∑ j, entry μ r i j q := by
  simp only [quadKer_eq]
  have h (i j : Fin 2) := integral_pair hμ i j q.1 q.2
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).1.const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (h i j).1.const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, (h i j).2, entry]
  ring

/-- §7.9: the mean of the part of second order. -/
theorem quadPart_facts (hμ : IsDriftLaw μ Q) (hr : 0 < r) :
    Integrable (quadPart r) (μ.prod (volume.restrict unitCell)) ∧
      ∫ p, quadPart r p ∂(μ.prod (volume.restrict unitCell)) = dipole μ r := by
  have hF := integrable_quadKer (μ := μ) hr
  have e : quadPart r = fun p => ∫ q, quadKer r p q := funext (quadPart_eq r)
  rw [e]
  refine ⟨hF.integral_prod_left, ?_⟩
  rw [integral_integral_swap hF]
  simp only [integral_quadKer hμ]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (entry_facts hr i j).1,
    dipole]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (entry_facts hr i j).1]
  exact Finset.sum_congr rfl fun j _ => (entry_facts hr i j).2

end PlanarDrift.SecondOrder
