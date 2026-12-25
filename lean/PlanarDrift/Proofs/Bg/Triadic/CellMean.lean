module

public import PlanarDrift.Proofs.Bg.Triadic.Averages
public import Mathlib.Analysis.Convex.Integral

/-! `Bg.CellMean.Stmt` (`b.triadic`, §6.3): the averages `G ↦ G_i` are increasing orthogonal
projections of `L²` of the square which converge to the identity. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.Triadic

variable {z : Plane} {l : ℝ} {i : ℕ}

section Norms

variable {E : Type*} [NormedAddCommGroup E] {f : Plane → E}

lemma squareMeasure_eq_smul (z : Plane) (hl : 0 < l) :
    squareMeasure z l = ENNReal.ofReal (l ^ 2)⁻¹ • volume.restrict (openSquare z l) := by
  rw [squareMeasure, volume_openSquare, ← ENNReal.ofReal_mul hl.le, ← sq,
    ENNReal.ofReal_inv_of_pos (by positivity)]

lemma isProbabilityMeasure_squareMeasure (z : Plane) (hl : 0 < l) :
    IsProbabilityMeasure (squareMeasure z l) := by
  constructor
  rw [squareMeasure_eq_smul z hl, Measure.smul_apply, Measure.restrict_apply_univ,
    volume_openSquare, ← ENNReal.ofReal_mul hl.le, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), ← sq, inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]

lemma memLp_squareMeasure (z : Plane) (hl : 0 < l) (hf : MemLp f 2 (volume.restrict
    (openSquare z l))) : MemLp f 2 (squareMeasure z l) := by
  rw [squareMeasure_eq_smul z hl]
  exact hf.smul_measure ENNReal.ofReal_ne_top

/-- The normalized `L²` norm is the `L²` norm on the square divided by the side. -/
lemma avgNorm_two_eq (z : Plane) (hl : 0 < l)
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    avgNorm 2 z l f = ENNReal.ofReal (√(∫ x in openSquare z l, ‖f x‖ ^ 2) / l) := by
  have hl2 : 0 < (l ^ 2)⁻¹ := by positivity
  have h0 : ENNReal.ofReal (l ^ 2)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 hl2).ne'
  rw [avgNorm, squareMeasure_eq_smul z hl, eLpNorm_smul_measure_of_ne_zero h0,
    hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), smul_eq_mul]
  have h1 : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by
    rw [ENNReal.toReal_div]
    norm_num
  have h2 : ∫ x in openSquare z l, ‖f x‖ ^ (2 : ℝ≥0∞).toReal =
      ∫ x in openSquare z l, ‖f x‖ ^ 2 := by
    simp
  rw [h1, h2, ENNReal.ofReal_rpow_of_pos hl2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, inv_eq_one_div (2 : ℝ),
    ← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_sq hl.le, inv_mul_eq_div]

lemma avgNorm_two_sq (z : Plane) (hl : 0 < l)
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    avgNorm 2 z l f ^ 2 = ENNReal.ofReal ((l ^ 2)⁻¹ * ∫ x in openSquare z l, ‖f x‖ ^ 2) := by
  have h0 : 0 ≤ ∫ x in openSquare z l, ‖f x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [avgNorm_two_eq z hl hf, ← ENNReal.ofReal_pow (by positivity), div_pow,
    Real.sq_sqrt h0, inv_mul_eq_div]

end Norms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {G : Plane → E}

/-- Pythagoras for the average and the oscillation. -/
lemma avgNorm_two_pythagoras (hl : 0 < l) (i : ℕ)
    (hG : MemLp G 2 (volume.restrict (openSquare z l))) :
    avgNorm 2 z l G ^ 2 = avgNorm 2 z l (cellMean z l i G) ^ 2 +
      avgNorm 2 z l (fun x => G x - cellMean z l i G x) ^ 2 := by
  have hA : MemLp (cellMean z l i G) 2 (volume.restrict (openSquare z l)) :=
    memLp_cellMean z l i G _ 2
  have hB : MemLp (fun x => G x - cellMean z l i G x) 2 (volume.restrict (openSquare z l)) :=
    hG.sub hA
  have horth : ∫ x in openSquare z l, ⟪cellMean z l i G x, G x⟫ =
      ∫ x in openSquare z l, ‖cellMean z l i G x‖ ^ 2 := by
    have h := setIntegral_inner_cellMean_comm hl i hG hA
    rw [cellMean_cellMean_coarse hl le_rfl (IntegrableOn.mono_set
      (hG.integrable (by norm_num)) subset_rfl)] at h
    simp only [real_inner_self_eq_norm_sq] at h
    rw [h]
    exact integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
  have hsum : ∫ x in openSquare z l, ‖G x‖ ^ 2 =
      (∫ x in openSquare z l, ‖cellMean z l i G x‖ ^ 2) +
        ∫ x in openSquare z l, ‖G x - cellMean z l i G x‖ ^ 2 := by
    have hGA : Integrable (fun x => ⟪cellMean z l i G x, G x⟫)
        (volume.restrict (openSquare z l)) := integrable_inner_of_memLp hA hG
    have e : (fun x => ‖G x - cellMean z l i G x‖ ^ 2) =
        fun x => ‖G x‖ ^ 2 - 2 * ⟪cellMean z l i G x, G x⟫ + ‖cellMean z l i G x‖ ^ 2 := by
      funext x
      rw [norm_sub_sq_real, real_inner_comm]
    have iG : Integrable (fun x => ‖G x‖ ^ 2) (volume.restrict (openSquare z l)) :=
      hG.integrable_norm_pow (by norm_num)
    have iA : Integrable (fun x => ‖cellMean z l i G x‖ ^ 2)
        (volume.restrict (openSquare z l)) := hA.integrable_norm_pow (by norm_num)
    have i1 : Integrable (fun x => ‖G x‖ ^ 2 - 2 * ⟪cellMean z l i G x, G x⟫)
        (volume.restrict (openSquare z l)) := iG.sub (hGA.const_mul 2)
    rw [e, integral_add i1 iA, integral_sub iG (hGA.const_mul 2), integral_const_mul, horth]
    ring
  have h1 : 0 ≤ (l ^ 2)⁻¹ * ∫ x in openSquare z l, ‖cellMean z l i G x‖ ^ 2 :=
    mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have h2 : 0 ≤ (l ^ 2)⁻¹ * ∫ x in openSquare z l, ‖G x - cellMean z l i G x‖ ^ 2 :=
    mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  rw [avgNorm_two_sq z hl hG, avgNorm_two_sq z hl hA, avgNorm_two_sq z hl hB,
    ← ENNReal.ofReal_add h1 h2, ← mul_add, hsum]

/-- The averages do not increase the norm. -/
lemma avgNorm_cellMean_le (hl : 0 < l) (i : ℕ)
    (hG : MemLp G 2 (volume.restrict (openSquare z l))) :
    avgNorm 2 z l (cellMean z l i G) ≤ avgNorm 2 z l G := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [avgNorm_two_pythagoras hl i hG]
  exact le_self_add

omit [CompleteSpace E] in
lemma cellMean_sub (hl : 0 ≤ l) {g : Plane → E} (hG : IntegrableOn G (openSquare z l))
    (hg : IntegrableOn g (openSquare z l)) (i : ℕ) (x : Plane) :
    cellMean z l i (G - g) x = cellMean z l i G x - cellMean z l i g x := by
  unfold cellMean
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ⨍ y in cell z l i k, (G - g) y =
      (⨍ y in cell z l i k, G y) - ⨍ y in cell z l i k, g y := by
    simp only [setAverage_eq, Pi.sub_apply]
    rw [integral_sub (hG.mono_set (cell_subset hl k)) (hg.mono_set (cell_subset hl k)), smul_sub]
  rw [this]
  exact congrFun (indicator_sub' (cell z l i k) (fun _ => ⨍ y in cell z l i k, G y)
    fun _ => ⨍ y in cell z l i k, g y) x

/-- The averages of a uniformly continuous function converge to it uniformly on the square. -/
lemma eventually_norm_cellMean_sub_le (hl : 0 < l) {g : Plane → E}
    (huc : UniformContinuous g) (hgi : IntegrableOn g (openSquare z l)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ᵐ x ∂volume.restrict (openSquare z l), ‖g x - cellMean z l i g x‖ ≤ δ := by
  obtain ⟨η, hη, hηg⟩ := Metric.uniformContinuous_iff.1 huc δ hδ
  have h13 : Tendsto (fun i : ℕ => 2 * (l / 3 ^ i)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num)
      (by norm_num)).const_mul (2 * l)
    rw [mul_zero] at this
    exact this.congr fun i => by
      rw [inv_pow, div_eq_mul_inv, mul_assoc]
  filter_upwards [h13.eventually (gt_mem_nhds hη)] with i hi
  filter_upwards [ae_restrict_mem (Norms.isOpen_openSquare z l).measurableSet,
    ae_restrict_of_ae (ae_mem_iUnion_cell z hl i)] with x hx hx'
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hx' hx)
  rw [cellMean_of_mem hl.le g hk, ← dist_eq_norm, dist_comm]
  have hdiam : ∀ y ∈ cell z l i k, dist y x < η := by
    intro y hy
    refine lt_of_le_of_lt ?_ hi
    have hs : 0 ≤ l / 3 ^ i := by positivity
    have hc : ∀ d : Fin 2, |y d - x d| ≤ l / 3 ^ i := by
      intro d
      have a := abs_lt.1 (hy d)
      have b := abs_lt.1 (hk d)
      push_cast at a b
      rw [abs_le]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity),
      Fin.sum_univ_two]
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (hc 0) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    nlinarith
  have hmem : (⨍ y in cell z l i k, g y) ∈ Metric.closedBall (g x) δ := by
    refine (convex_closedBall (g x) δ).set_average_mem Metric.isClosed_closedBall
      (volume_cell_ne_zero hl k) (volume_cell_ne_top k) ?_
      (hgi.mono_set (cell_subset hl.le k))
    filter_upwards [ae_restrict_mem (measurableSet_cell k)] with y hy
    exact (hηg (hdiam y hy)).le
  exact hmem

/-- The averages converge in `L²`. -/
lemma tendsto_avgNorm_sub_cellMean (hl : 0 < l)
    (hG : MemLp G 2 (volume.restrict (openSquare z l))) :
    Tendsto (fun i => avgNorm 2 z l (fun x => G x - cellMean z l i G x)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hP := isProbabilityMeasure_squareMeasure z hl
  obtain ⟨δ, hδ0, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (3 * δ) ≤ ε := by
    obtain ⟨r, hr0, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have hr : (0 : ℝ) < r := by exact_mod_cast hr0
    refine ⟨r / 3, by positivity, ?_⟩
    rw [mul_div_cancel₀ (r : ℝ) (by norm_num), ENNReal.ofReal_coe_nnreal]
    exact hrε.le
  have hGs := memLp_squareMeasure z hl hG
  set c : ℝ≥0∞ := ENNReal.ofReal (l ^ 2)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal with hc
  have hc0 : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hη : ENNReal.ofReal δ / (c + 1) ≠ 0 :=
    ENNReal.div_ne_zero.2 ⟨(ENNReal.ofReal_pos.2 hδ0).ne',
      ENNReal.add_ne_top.2 ⟨hc0, ENNReal.one_ne_top⟩⟩
  obtain ⟨g, hgc, hgG, hgcont, hg2⟩ := hG.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hη
  have huc := hgc.uniformContinuous_of_continuous hgcont
  have hgi : IntegrableOn g (openSquare z l) := hg2.integrable (by norm_num)
  have hGi : IntegrableOn G (openSquare z l) := hG.integrable (by norm_num)
  have h1 : avgNorm 2 z l (G - g) ≤ ENNReal.ofReal δ := by
    have h0 : ENNReal.ofReal (l ^ 2)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [avgNorm, squareMeasure_eq_smul z hl, eLpNorm_smul_measure_of_ne_zero h0, smul_eq_mul,
      ← hc]
    refine (mul_le_mul' (le_self_add (b := 1)) hgG).trans ?_
    exact ENNReal.mul_div_le
  have hGg : MemLp (G - g) 2 (volume.restrict (openSquare z l)) := hG.sub hg2
  filter_upwards [eventually_norm_cellMean_sub_le hl huc hgi hδ0] with i hi
  have h3 : avgNorm 2 z l (fun x => g x - cellMean z l i g x) ≤ ENNReal.ofReal δ := by
    have hae : ∀ᵐ x ∂squareMeasure z l, ‖g x - cellMean z l i g x‖ ≤ δ := by
      rw [squareMeasure_eq_smul z hl]
      exact Measure.ae_smul_measure hi _
    have hm : AEStronglyMeasurable (fun x => g x - cellMean z l i g x) (squareMeasure z l) :=
      (memLp_squareMeasure z hl (hg2.sub (memLp_cellMean z l i g _ 2))).aestronglyMeasurable
    have := eLpNorm_le_of_ae_bound (p := 2) hm hae
    simpa [avgNorm] using this
  have h4 : avgNorm 2 z l (cellMean z l i (G - g)) ≤ ENNReal.ofReal δ :=
    (avgNorm_cellMean_le hl i hGg).trans h1
  have e : (fun x => G x - cellMean z l i G x) =
      ((G - g) + fun x => g x - cellMean z l i g x) - cellMean z l i (G - g) := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [cellMean_sub hl.le hGi hgi]
    abel
  have m1 : MemLp (G - g) 2 (squareMeasure z l) := memLp_squareMeasure z hl hGg
  have m2 : MemLp (fun x => g x - cellMean z l i g x) 2 (squareMeasure z l) :=
    memLp_squareMeasure z hl (hg2.sub (memLp_cellMean z l i g _ 2))
  have m3 : MemLp (cellMean z l i (G - g)) 2 (squareMeasure z l) :=
    memLp_squareMeasure z hl (memLp_cellMean z l i _ _ 2)
  have t1 : avgNorm 2 z l (fun x => G x - cellMean z l i G x) ≤
      avgNorm 2 z l (G - g) + avgNorm 2 z l (fun x => g x - cellMean z l i g x) +
        avgNorm 2 z l (cellMean z l i (G - g)) := by
    rw [e]
    refine (eLpNorm_sub_le (by norm_num)).trans
      (add_le_add ?_ le_rfl)
    exact eLpNorm_add_le (by norm_num)
  refine t1.trans (((add_le_add (add_le_add h1 h3) h4).trans (le_of_eq ?_)).trans hδε)
  rw [← ENNReal.ofReal_add hδ0.le hδ0.le, ← ENNReal.ofReal_add (by positivity) hδ0.le]
  congr 1
  ring

end PlanarDrift.Triadic

namespace PlanarDrift

open Triadic

/-- `b.triadic`, the averages (§6.3). -/
theorem Bg.CellMean.proof : Bg.CellMean.Stmt := by
  intro E _ _ _ z l G H hl hG hH
  have hGi : IntegrableOn G (openSquare z l) := hG.integrable (by norm_num)
  refine ⟨fun i K x hx => cellMean_of_mem hl.le G hx,
    fun i => ⟨memLp_cellMean z l i G _ 2, setIntegral_inner_cellMean_comm hl i hG hH⟩,
    fun i j hij => cellMean_cellMean_coarse hl hij hGi,
    fun i j hij => cellMean_cellMean_fine hl hij G,
    fun i => avgNorm_two_pythagoras hl i hG, tendsto_avgNorm_sub_cellMean hl hG⟩

end PlanarDrift

end
