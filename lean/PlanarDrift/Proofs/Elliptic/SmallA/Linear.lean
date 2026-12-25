module

public import PlanarDrift.Proofs.Elliptic.SmallA.Scale
public import PlanarDrift.Statements.Elliptic.Small
public import PlanarDrift.Proofs.Elliptic.SmallB.Cells

/-! Section 5, Step 2 (§5.1): the linear part of the residual at a point and its increments
are linear functionals of the drift with kernels in `L²`, so they have Gaussian tails. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.SmallB (measurable_meanDrift norm_meanDrift_le)

namespace PlanarDrift.SmallA

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {η r : ℝ}

/-- The centered drift. -/
noncomputable def centered (μ : Measure Drift) (b : Drift) (y : Plane) : Plane :=
  b y - meanDrift μ y

theorem measurable_centered (b : Drift) : Measurable (centered μ b) :=
  b.measurable_coe.sub measurable_meanDrift

theorem norm_centered_le (b : Drift) (y : Plane) : ‖centered μ b y‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  linarith [b.norm_value_le y, norm_meanDrift_le (μ := μ) y]

omit [IsProbabilityMeasure μ] in
theorem centered_apply (b : Drift) (y : Plane) : b y - meanDrift μ y = centered μ b y := by
  rw [centered]

omit [IsProbabilityMeasure μ] in
theorem linearResidual_eq (η r : ℝ) (b : Drift) :
    linearResidual μ η r b = vec r fun y => η • centered μ b y := by
  funext x
  rw [linearResidual, vec_def]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [smul_smul, centered, mul_comm η]

theorem aesm_drive (η : ℝ) (b : Drift) :
    AEStronglyMeasurable (fun y => η • centered μ b y) volume :=
  ((measurable_centered b).const_smul η).aestronglyMeasurable

theorem norm_drive_le (hη : 0 ≤ η) (b : Drift) : ∀ᵐ y, ‖η • centered μ b y‖ ≤ 2 * η :=
  .of_forall fun y => by
    rw [norm_smul, Real.norm_of_nonneg hη]
    nlinarith [norm_centered_le (μ := μ) b y]

theorem continuous_linearResidual (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) :
    Continuous (linearResidual μ η r b) := by
  rw [linearResidual_eq]
  exact (contDiff_vec hr (aesm_drive η b) (norm_drive_le hη b)).continuous

/-- A component of `r 𝐞_r^lin` as a linear functional. -/
theorem linearResidual_apply (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (x : Plane) (i : Fin 2) :
    Integrable (fun y => ⟪(r * η * smoothing r (x - y)) • EuclideanSpace.single i (1 : ℝ),
      centered μ b y⟫) ∧
    r * linearResidual μ η r b x i =
      ∫ y, ⟪(r * η * smoothing r (x - y)) • EuclideanSpace.single i (1 : ℝ), centered μ b y⟫ := by
  have h1 := integrable_vec hr (aesm_drive (μ := μ) η b) (norm_drive_le hη b) x
  have h2 := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integral_comp_comm h1
  have h3 := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integrable_comp h1
  have e (y : Plane) : ⟪(r * η * smoothing r (x - y)) • EuclideanSpace.single i (1 : ℝ),
      centered μ b y⟫ = r * (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)
        (smoothing r (x - y) • η • centered μ b y) := by
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left, map_smul, map_smul]
    simp only [map_one, one_mul, smul_eq_mul, PiLp.proj_apply]
    ring
  simp only [e]
  refine ⟨h3.const_mul r, ?_⟩
  rw [integral_const_mul, h2, linearResidual_eq, vec_def]
  rfl

theorem memLp_smoothing (hr : 0 < r) (x : Plane) :
    MemLp (fun y => smoothing r (x - y)) 2 volume := by
  have h := ((Kernels.memLp_yukawa (by positivity : 0 < (r ^ 2)⁻¹) (p := 2) (by norm_num)
    (by norm_num)).const_mul (r ^ 2)⁻¹).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)
  exact h

/-- The kernels in units of `r`. -/
theorem integral_smoothing_sq (hr : 0 < r) (x x' : Plane) :
    ∫ y, (smoothing r (x - y)) ^ 2 = (r ^ 2)⁻¹ * ∫ w, yukawa 1 w ^ 2 ∧
    ∫ y, (smoothing r (x - y) - smoothing r (x' - y)) ^ 2 =
      (r ^ 2)⁻¹ * ∫ w, (yukawa 1 (w + r⁻¹ • (x - x')) - yukawa 1 w) ^ 2 := by
  constructor
  · have h := integral_unit r fun w : Plane => yukawa 1 w ^ 2
    rw [integral_sub_left_eq_self (fun y => smoothing r y ^ 2) volume x]
    simp only [smoothing, yukawa_unit hr, mul_pow]
    rw [integral_const_mul, h, smul_eq_mul]
    field_simp
  · have h := integral_unit r fun w : Plane =>
      (yukawa 1 (w + r⁻¹ • (x - x')) - yukawa 1 w) ^ 2
    rw [← integral_sub_left_eq_self _ volume x']
    simp only [sub_sub_cancel, smoothing, yukawa_unit hr, ← mul_sub, mul_pow]
    rw [integral_const_mul]
    have e (y : Plane) : r⁻¹ • (x - (x' - y)) = r⁻¹ • y + r⁻¹ • (x - x') := by
      rw [← smul_add]; congr 1; abel
    simp only [e]
    rw [h, smul_eq_mul]
    field_simp

/-- The Gaussian tail of a functional with the kernel `g e_i`. -/
theorem component_tail {C c : ℝ} (hconc : ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ),
    IsDriftLaw μ Q → ∀ K : Plane → Plane, Integrable K → MemLp K 2 volume → ∀ t : ℝ, 0 ≤ t →
    μ {b | t * √(∫ x, ‖K x‖ ^ 2) < |∫ x, ⟪K x, b x - meanDrift μ x⟫|} ≤
      ENNReal.ofReal (C * Real.exp (-(c * t ^ 2)))) {Q : ℝ} (hμ : IsDriftLaw μ Q)
    {g : Plane → ℝ} (hg1 : Integrable g) (hg2 : MemLp g 2 volume) {N : ℝ} (hN : 0 ≤ N)
    (hgN : ∫ y, g y ^ 2 ≤ N ^ 2) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    μ {b : Drift | t * N < |∫ y, ⟪g y • EuclideanSpace.single i (1 : ℝ), centered μ b y⟫|} ≤
      ENNReal.ofReal (C * Real.exp (-(c * t ^ 2))) := by
  have hK2 : MemLp (fun y => g y • (EuclideanSpace.single i (1 : ℝ) : Plane)) 2 volume := by
    refine hg2.of_le (hg2.aestronglyMeasurable.smul_const _) (.of_forall fun y => ?_)
    rw [norm_smul]; simp
  refine le_trans (measure_mono fun b hb => ?_) (hconc μ Q hμ
    (fun y => g y • EuclideanSpace.single i (1 : ℝ)) (hg1.smul_const _) hK2 t ht)
  simp only [mem_ofPred_eq, centered_apply] at hb ⊢
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ ht) hb
  refine Real.sqrt_le_iff.2 ⟨hN, le_trans (le_of_eq ?_) hgN⟩
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp

/-- `§5.1`: the tails of `r 𝐞_r^lin` at a point and of its increments. -/
theorem exists_linear_tails (h : BC.ConcentrationL2.Stmt) : ∃ C c N : ℝ, 0 < C ∧ 0 < c ∧ 0 < N ∧
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η r : ℝ), IsDriftLaw μ Q → 0 < η → 0 < r →
    ∀ (i : Fin 2) (x x' : Plane) (t : ℝ), 0 ≤ t →
      μ {b | t * (N * η) < |r * linearResidual μ η r b x i|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * t ^ 2))) ∧
      μ {b | t * (N * η * (‖x - x'‖ / r) ^ (0.995 : ℝ)) <
          |r * linearResidual μ η r b x i - r * linearResidual μ η r b x' i|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * t ^ 2))) := by
  obtain ⟨C, c, hC, hc, hconc⟩ := h
  obtain ⟨M, hM⟩ := Bg.YukawaModulus.proof
  set I := ∫ w, yukawa 1 w ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  refine ⟨C, c, 1 + I + |M|, hC, hc, by positivity, fun μ _ Q η r hμ hη hr i x x' t ht => ?_⟩
  have hs1 (x : Plane) : Integrable fun y => smoothing r (x - y) :=
    (integrable_smoothing hr).comp_sub_left x
  obtain ⟨e1, e2⟩ := integral_smoothing_sq hr x x'
  constructor
  · simp only [(linearResidual_apply hη.le hr _ x i).2]
    refine component_tail hconc hμ ((hs1 x).const_mul _) ((memLp_smoothing hr x).const_mul _)
      (by positivity) ?_ i ht
    simp only [mul_pow]
    rw [integral_const_mul, e1, ← hI]
    calc r ^ 2 * η ^ 2 * ((r ^ 2)⁻¹ * I) = I * η ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg M]) (sq_nonneg _)
  · have e (b : Drift) : r * linearResidual μ η r b x i - r * linearResidual μ η r b x' i =
        ∫ y, ⟪(r * η * (smoothing r (x - y) - smoothing r (x' - y))) •
          EuclideanSpace.single i (1 : ℝ), centered μ b y⟫ := by
      obtain ⟨j1, h1⟩ := linearResidual_apply (μ := μ) hη.le hr b x i
      obtain ⟨j2, h2⟩ := linearResidual_apply (μ := μ) hη.le hr b x' i
      rw [h1, h2, ← integral_sub j1 j2]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [← inner_sub_left, ← sub_smul, ← mul_sub]
    simp only [e]
    refine component_tail hconc hμ (((hs1 x).sub (hs1 x')).const_mul _)
      (((memLp_smoothing hr x).sub (memLp_smoothing hr x')).const_mul _) (by positivity) ?_ i ht
    simp only [mul_pow, Pi.sub_apply]
    rw [integral_const_mul, e2]
    have h3 := (hM (r⁻¹ • (x - x'))).2.1
    have h4 : ‖r⁻¹ • (x - x')‖ = ‖x - x'‖ / r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
    rw [h4] at h3
    set d := (‖x - x'‖ / r) ^ (0.995 : ℝ)
    calc _ ≤ r ^ 2 * η ^ 2 * ((r ^ 2)⁻¹ * (M * d) ^ 2) := by gcongr
      _ = |M| ^ 2 * (η ^ 2 * d ^ 2) := by rw [sq_abs]; field_simp
      _ ≤ (1 + I + |M|) ^ 2 * (η ^ 2 * d ^ 2) := by gcongr; linarith
      _ = _ := by ring

end PlanarDrift.SmallA
