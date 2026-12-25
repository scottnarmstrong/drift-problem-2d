module

public import PlanarDrift.Statements.Elliptic.Small
public import PlanarDrift.Statements.Model.Drift
public import PlanarDrift.Statements.Model.Resolvent
import PlanarDrift.Proofs.Bg.Harmonic.PeriodicOp
import PlanarDrift.Proofs.Elliptic.SmallA.Resolve
import PlanarDrift.Proofs.Model.Drift.Mean
import PlanarDrift.Proofs.Model.Resolvent.Poly
import PlanarDrift.Proofs.Model.Resolvent.Unique
import Mathlib.MeasureTheory.Function.Floor
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `BC.Diffusivity` (Lemma 5.1 (ii), §5.1, proof §5.1): `|ā_r - 1| ≤ C (ηr)²`. For each
drift and each starting point `𝐄|X_T - x|² = 4r² - 2r²η (V + O(ηr²))`, where
`V = ∫ G_r(z) b(x-z)·(-z) dz` is linear in the drift, and the mean of `V` over the drift and over
the cell of the starting point is zero. No smallness of `ηr` is needed beyond `ηr ≤ 1`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace SmallA

/-- The representative of a point in the unit cell. -/
noncomputable def fractPoint (x : Plane) : Plane := WithLp.toLp 2 fun i => Int.fract (x i)

theorem fractPoint_eq (x : Plane) : fractPoint x = x + latticePoint fun i => -⌊x i⌋ := by
  ext i
  simp [fractPoint, latticePoint, Int.fract, sub_eq_add_neg]

theorem measurable_fractPoint : Measurable fractPoint := by
  unfold fractPoint
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => ?_)
  exact (measurable_fract : Measurable (Int.fract : ℝ → ℝ)).comp
    (by fun_prop : Continuous fun x : Plane => x i).measurable

/-- The integral over a cell of a translate of a function which is periodic almost everywhere. -/
theorem integral_translate {f : Plane → ℝ} {B : ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hper : ∀ k : Fin 2 → ℤ, ∀ᵐ x, f (x + latticePoint k) = f x)
    (hmean : ∫ x in unitCell, f x = 0) (y : Plane) : ∫ x in unitCell, f (x - y) = 0 := by
  have h1 : (fun x => f (fractPoint x)) =ᵐ[volume] f := by
    filter_upwards [ae_all_iff.2 hper] with x hx
    rw [fractPoint_eq]; exact hx _
  have h2 : Harmonic.PerMeanZero (fun x => f (fractPoint x)) B :=
    { meas := hf.comp measurable_fractPoint
      bound := fun x => hB _
      per := fun x k => by
        congr 1
        ext i
        simp [fractPoint, latticePoint]
      mean := by rw [integral_congr_ae (ae_restrict_of_ae h1), hmean] }
  rw [← h2.integral_translate y]
  have h3 : (fun x => f (x - y)) =ᵐ[volume] fun x => f (fractPoint (x - y)) :=
    ((measurePreserving_sub_right volume y).quasiMeasurePreserving.ae h1).mono fun x hx => hx.symm
  exact integral_congr_ae (ae_restrict_of_ae h3)

/-- The linear part `G_r * f(x)` for `f(y) = b(y)·(y-x)`, §5.1. -/
noncomputable def linPart (r : ℝ) (p : Drift × Plane) : ℝ :=
  ∫ z, smoothing r z * ⟪p.1 (p.2 - z), -z⟫

theorem linPart_eq (r : ℝ) (b : Drift) (x : Plane) :
    ∫ y, smoothing r (x - y) * ⟪b y, y - x⟫ = linPart r (b, x) := by
  rw [linPart, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [sub_sub_cancel]
  rw [show x - z - x = -z by abel]

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {Q r : ℝ}

theorem integrable_linPart_kernel (hr : 0 < r) :
    Integrable (fun q : (Drift × Plane) × Plane => smoothing r q.2 * ⟪q.1.1 (q.1.2 - q.2), -q.2⟫)
      ((μ.prod (volume.restrict unitCell)).prod volume) := by
  obtain ⟨_, _, h2⟩ := exists_moments
  have hval : Measurable fun q : (Drift × Plane) × Plane => q.1.1 (q.1.2 - q.2) :=
    Drift.measurable_value_comp (measurable_fst.comp measurable_fst)
      ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hin : Measurable fun q : (Drift × Plane) × Plane => ⟪q.1.1 (q.1.2 - q.2), -q.2⟫ :=
    (continuous_inner (𝕜 := ℝ)).measurable.comp (hval.prodMk measurable_snd.neg)
  refine ((h2 r hr).1.comp_snd (μ.prod (volume.restrict unitCell))).mono'
    ((integrable_smoothing hr).aestronglyMeasurable.comp_snd.mul hin.aestronglyMeasurable)
    (.of_forall fun q => ?_)
  rw [norm_mul, Real.norm_of_nonneg (smoothing_nonneg r _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (smoothing_nonneg r _)
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_neg]
  exact mul_le_of_le_one_left (norm_nonneg _) (Drift.norm_value_le _ _)

/-- The mean of the drift at `x - z` over the drift and the point `x` of the cell, §5.1. -/
theorem integral_value_sub (hM : Drift.Mean.Stmt) (hμ : IsDriftLaw μ Q) (z : Plane) :
    Integrable (fun p : Drift × Plane => p.1 (p.2 - z)) (μ.prod (volume.restrict unitCell)) ∧
    ∫ p : Drift × Plane, p.1 (p.2 - z) ∂(μ.prod (volume.restrict unitCell)) = 0 := by
  obtain ⟨hper, hmean, -⟩ := hM μ Q hμ
  have hv1 : Measurable fun p : Drift × Plane => p.1 (p.2 - z) :=
    Drift.measurable_value_comp measurable_fst (measurable_snd.sub_const z)
  have hi : Integrable (fun p : Drift × Plane => p.1 (p.2 - z))
      (μ.prod (volume.restrict unitCell)) :=
    Integrable.of_bound hv1.aestronglyMeasurable 1 (.of_forall fun p => Drift.norm_value_le _ _)
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi]
  have hm : Measurable fun x : Plane => ∫ b : Drift, b x ∂μ :=
    (Drift.measurable_value.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have hb (x : Plane) : ‖∫ b : Drift, b x ∂μ‖ ≤ 1 :=
    (norm_integral_le_of_norm_le_const (.of_forall fun b =>
      Drift.norm_value_le b x)).trans (by simp)
  have hii : IntegrableOn (fun x : Plane => ∫ b : Drift, b (x - z) ∂μ) unitCell :=
    Integrable.of_bound (hm.comp (measurable_sub_const z)).aestronglyMeasurable 1
      (.of_forall fun x => hb _)
  have hii0 : IntegrableOn (fun x : Plane => ∫ b : Drift, b x ∂μ) unitCell :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun x => hb _)
  ext i
  have e1 := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integral_comp_comm hii
  have e0 := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integral_comp_comm hii0
  rw [hmean, map_zero] at e0
  refine e1.symm.trans ?_
  exact integral_translate (f := fun x => (∫ b : Drift, b x ∂μ) i) (B := 1)
    ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.measurable.comp hm)
    (fun x => (Hoelder.abs_apply_le_norm _ i).trans (hb x))
    (fun k => (hper k).mono fun x hx => by simp only [hx]) e0 z

theorem linPart_facts (hM : Drift.Mean.Stmt) (hμ : IsDriftLaw μ Q) (hr : 0 < r) :
    Integrable (linPart r) (μ.prod (volume.restrict unitCell)) ∧
      ∫ p, linPart r p ∂(μ.prod (volume.restrict unitCell)) = 0 := by
  have hF := integrable_linPart_kernel (μ := μ) hr
  refine ⟨hF.integral_prod_left, ?_⟩
  have h3 := integral_integral_swap (f := fun (p : Drift × Plane) (z : Plane) =>
    smoothing r z * ⟪p.1 (p.2 - z), -z⟫) hF
  refine h3.trans (integral_eq_zero_of_ae (.of_forall fun z => ?_))
  obtain ⟨hi, h4⟩ := integral_value_sub hM hμ z
  have h5 := (innerSL ℝ (-z)).integral_comp_comm hi
  rw [h4, map_zero] at h5
  simp only [Pi.zero_apply]
  rw [integral_const_mul]
  refine mul_eq_zero_of_right _ (Eq.trans (integral_congr_ae (.of_forall fun p => ?_)) h5)
  exact (real_inner_comm _ _)

/-- An integral between two functions which differ from an integrable one by constants. -/
theorem abs_toReal_sub_le {α : Type*} [MeasurableSpace α] {π : Measure α} [IsProbabilityMeasure π]
    {a : α → ℝ} {T : α → ℝ} {m D : ℝ} (hm : 0 ≤ m) (hD : 0 ≤ D) (ha : Integrable a π)
    (ham : ∫ p, a p ∂π = m) (hT : ∀ p, 0 ≤ T p) (h : ∀ p, |T p - a p| ≤ D) {L : ℝ≥0∞}
    (hL1 : ∫⁻ p, ENNReal.ofReal (a p - D) ∂π ≤ L) (hL2 : L ≤ ∫⁻ p, ENNReal.ofReal (a p + D) ∂π) :
    |L.toReal - m| ≤ D := by
  have hc : Integrable (fun _ : α => D) π := integrable_const _
  have e2 : ∫⁻ p, ENNReal.ofReal (a p + D) ∂π = ENNReal.ofReal (m + D) := by
    have h0 : ∀ᵐ p ∂π, 0 ≤ a p + D := .of_forall fun p => by
      linarith [hT p, (abs_le.1 (h p)).2]
    have hi : Integrable (fun p => a p + D) π := ha.add hc
    rw [← ofReal_integral_eq_lintegral_ofReal hi h0, integral_add ha hc, ham]
    simp
  rw [e2] at hL2
  have hLt : L ≠ ∞ := (hL2.trans_lt ENNReal.ofReal_lt_top).ne
  have u : L.toReal ≤ m + D := ENNReal.toReal_le_of_le_ofReal (by positivity) hL2
  have l : m - D ≤ L.toReal := by
    have e3 : m - D = ∫ p, (a p - D) ∂π := by rw [integral_sub ha hc, ham]; simp
    have hi : Integrable (fun p => a p - D) π := ha.sub hc
    rw [e3, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hLt hL1)
  rw [abs_le]
  constructor <;> linarith

end SmallA

open SmallA in
theorem BC.Diffusivity.proof : BC.Diffusivity.Stmt := by
  have hU := Resolvent.Unique.proof
  have hP := Resolvent.Poly.proof
  have hL := Resolvent.Law.proof
  have hS := Resolvent.Solves.proof
  have hM := Drift.Mean.proof
  obtain ⟨C, hC, hcmp⟩ := exists_comparison hL hS hU
  obtain ⟨_, _, hlaw⟩ := exists_law_moments hL
  refine ⟨C, 1, hC, one_pos, fun μ _ Q η r hμ hη hr hA => ?_⟩
  obtain ⟨hVi, hV0⟩ := linPart_facts (r := r) hM hμ hr
  set π := μ.prod (volume.restrict unitCell) with hπ
  have : IsProbabilityMeasure π := by rw [hπ]; infer_instance
  set T : Drift × Plane → ℝ := fun p => ∫ y, ‖y - p.2‖ ^ 2 ∂(resolventLaw η p.1 r p.2) with hT
  set a : Drift × Plane → ℝ := fun p => 4 * r ^ 2 - 2 * r ^ 2 * η * linPart r p with ha
  set D : ℝ := 2 * r ^ 2 * η * (C * (η * r ^ 2)) with hD
  have hTa (p : Drift × Plane) : |T p - a p| ≤ D := by
    have h1 := (hP η r p.1 hη.le hr p.1.measurable_coe p.1.norm_value_le).2.2.2 p.2 p.2
    have h2 := hcmp η r p.1 hη.le hr hA p.1.measurable_coe p.1.norm_value_le p.2
    rw [linPart_eq] at h2
    simp only [hT, ha, h1, sub_self, norm_zero]
    rw [show ∀ u v : ℝ, (0 : ℝ) ^ 2 + 4 * r ^ 2 - 2 * r ^ 2 * η * u -
      (4 * r ^ 2 - 2 * r ^ 2 * η * v) = -(2 * r ^ 2 * η * (u - v)) from fun u v => by ring,
      abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * r ^ 2 * η)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hTe (b : Drift) (x : Plane) : ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x) =
      ENNReal.ofReal (T (b, x)) := by
    have h1 := (hlaw η r b hη.le hr hA b.measurable_coe b.norm_value_le x).2.2.1
    rw [hT, ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hai : Integrable a π := (integrable_const _).sub (hVi.const_mul _)
  have ham : ∫ p, a p ∂π = 4 * r ^ 2 := by
    rw [ha, integral_sub (integrable_const _) (hVi.const_mul _),
      integral_const_mul (2 * r ^ 2 * η), hV0]
    simp
  have hprod (d : ℝ) : ∫⁻ p, ENNReal.ofReal (a p + d) ∂π =
      ∫⁻ b, (∫⁻ x in unitCell, ENNReal.ofReal (a (b, x) + d)) ∂μ :=
    lintegral_prod _ (hai.add (integrable_const d)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have key := abs_toReal_sub_le (π := π) (a := a) (T := T) (m := 4 * r ^ 2) (D := D)
    (L := ∫⁻ b : Drift, (∫⁻ x in unitCell, ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x)) ∂μ)
    (by positivity) (by positivity) hai ham (fun p => integral_nonneg fun y => by positivity) hTa
    (by
      have h1 := hprod (-D)
      simp only [← sub_eq_add_neg] at h1
      rw [h1]
      refine lintegral_mono fun b => lintegral_mono fun x => ?_
      simp only [hTe]
      exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hTa (b, x))).1]))
    (by
      rw [hprod D]
      refine lintegral_mono fun b => lintegral_mono fun x => ?_
      simp only [hTe]
      exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hTa (b, x))).2]))
  rw [runningDiffusivity]
  have h4 : 0 < 4 * r ^ 2 := by positivity
  rw [div_sub_one h4.ne', abs_div, abs_of_pos h4, div_le_iff₀ h4]
  refine key.trans ?_
  rw [hD]
  nlinarith [mul_nonneg hC.le (sq_nonneg (η * r ^ 2))]

end PlanarDrift
