module

public import PlanarDrift.Proofs.Elliptic.SmallA.Scale
import Mathlib.Analysis.Complex.ExponentialBounds
public import PlanarDrift.Proofs.Elliptic.SmallB.Cells
import PlanarDrift.Proofs.Bg.Basic.Vector

/-! Section 5, Step 3 (§5.1): the sum over the unit cells of the squares of the integrals of
`|∇G_r(x-·)|` is at most `C (1 + log r)` in the original units. The integral over a cell is at most
`C (1+|x-y|)⁻¹ e^{-|x-y|/2r}` for every point `y` of the cell, so no lattice points are counted. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.SmallB (volume_real_cellAt volume_cellAt_ne_top)

namespace PlanarDrift.SmallA

variable {r : ℝ}

/-- The majorant of the integrals over the cells. -/
noncomputable def cellBound (r : ℝ) (z : Plane) : ℝ :=
  (1 + ‖z‖)⁻¹ * Real.exp (-(‖z‖ / (2 * r)))

theorem cellBound_nonneg (r : ℝ) (z : Plane) : 0 ≤ cellBound r z := by
  unfold cellBound; positivity

theorem continuous_cellBound (r : ℝ) : Continuous (cellBound r) := by
  unfold cellBound
  refine (Continuous.inv₀ (by fun_prop) fun z => ?_).mul (by fun_prop)
  positivity

theorem cellBound_sq (r : ℝ) (z : Plane) :
    cellBound r z ^ 2 = ((1 + ‖z‖)⁻¹) ^ 2 * Real.exp (-(r⁻¹ * ‖z‖)) := by
  rw [cellBound, mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  field_simp

theorem integrable_cellBound_sq (hr : 0 < r) : Integrable fun z => cellBound r z ^ 2 := by
  refine (Kernels.integrable_norm_rpow_mul_exp (a := 0) (c := r⁻¹) (by norm_num)
    (by positivity)).mono' ((continuous_cellBound r).pow 2).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), cellBound_sq, neg_zero, Real.rpow_zero]
  refine mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ?_))
    (Real.exp_pos _).le
  linarith [norm_nonneg z]

/-- The integral in polar coordinates, §5.1. -/
theorem integral_cellBound_sq_le (hr : 1 ≤ r) :
    ∫ z, cellBound r z ^ 2 ≤ 2 * Real.pi * (2 + Real.log r) := by
  have hr0 : 0 < r := by linarith
  set f : ℝ → ℝ := fun s => ((1 + s)⁻¹) ^ 2 * Real.exp (-(r⁻¹ * s)) with hf
  have h1 := integral_fun_norm_addHaar (volume : Measure Plane) f
  have h2 : ∫ z, cellBound r z ^ 2 = ∫ z : Plane, f ‖z‖ :=
    integral_congr_ae (.of_forall fun z => cellBound_sq r z)
  have hball : volume.real (Metric.ball (0 : Plane) 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  have i1 : IntegrableOn (fun s : ℝ => (1 + s)⁻¹) (Ioc 0 r) := by
    refine (ContinuousOn.integrableOn_Icc fun s hs => ?_).mono_set Ioc_subset_Icc_self
    have : 1 + s ≠ 0 := by linarith [hs.1]
    exact (ContinuousAt.inv₀ (by fun_prop) this).continuousWithinAt
  have i2 : IntegrableOn (fun s : ℝ => r⁻¹ * Real.exp (-r⁻¹ * s)) (Ioi r) :=
    (integrableOn_exp_mul_Ioi (by simpa using hr0) r).const_mul _
  have v1 : ∫ s in Ioc 0 r, (1 + s)⁻¹ ≤ 1 + Real.log r := by
    rw [← intervalIntegral.integral_of_le hr0.le,
      intervalIntegral.integral_comp_add_left (fun s : ℝ => s⁻¹) 1,
      integral_inv_of_pos (by norm_num) (by linarith)]
    calc Real.log ((1 + r) / (1 + 0)) ≤ Real.log (2 * r) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log r := Real.log_mul (by norm_num) hr0.ne'
      _ ≤ _ := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have v2 : ∫ s in Ioi r, r⁻¹ * Real.exp (-r⁻¹ * s) ≤ 1 := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by simpa using hr0)]
    have h3 : Real.exp (-r⁻¹ * r) ≤ 1 := Real.exp_le_one_iff.2 (by
      rw [neg_mul, inv_mul_cancel₀ hr0.ne']; norm_num)
    calc _ = Real.exp (-r⁻¹ * r) := by field_simp
      _ ≤ 1 := h3
  have key : ∫ s in Ioi (0 : ℝ), s * f s ≤ 2 + Real.log r := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 r ∪ Ioi r := (Ioc_union_Ioi_eq_Ioi hr0.le).symm
    have b0 (s : ℝ) (hs : 0 < s) : 0 ≤ s * f s := by simp only [hf]; positivity
    have b (s : ℝ) (hs : 0 < s) : s * f s ≤ (1 + s)⁻¹ * Real.exp (-r⁻¹ * s) := by
      have h4 : s * (1 + s)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
      calc s * f s = s * (1 + s)⁻¹ * ((1 + s)⁻¹ * Real.exp (-r⁻¹ * s)) := by
            simp only [hf, neg_mul]; ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) h4
    have b1 (s : ℝ) (hs : s ∈ Ioc 0 r) : s * f s ≤ (1 + s)⁻¹ := by
      refine (b s hs.1).trans (mul_le_of_le_one_right (by have := hs.1; positivity)
        (Real.exp_le_one_iff.2 ?_))
      have := hs.1
      rw [neg_mul, neg_nonpos]; positivity
    have b2 (s : ℝ) (hs : s ∈ Ioi r) : s * f s ≤ r⁻¹ * Real.exp (-r⁻¹ * s) := by
      have hs' : r < s := hs
      refine (b s (hr0.trans hs)).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      exact inv_anti₀ hr0 (by linarith)
    have hm : Measurable fun s => s * f s := by simp only [hf]; fun_prop
    have j1 : IntegrableOn (fun s => s * f s) (Ioc 0 r) := by
      refine i1.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (b0 s hs.1)]; exact b1 s hs
    have j2 : IntegrableOn (fun s => s * f s) (Ioi r) := by
      refine i2.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (b0 s (hr0.trans hs))]; exact b2 s hs
    rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi j1 j2]
    have := setIntegral_mono_on j1 i1 measurableSet_Ioc b1
    have := setIntegral_mono_on j2 i2 measurableSet_Ioi b2
    linarith
  rw [h2, h1, hball]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key Real.pi_pos.le) (by norm_num)

theorem inv_norm_le (z : Plane) : ‖z‖⁻¹ ≤ 1 + 3 * (‖z‖ ^ (-1 : ℝ) * Real.exp (-(1 * ‖z‖))) := by
  rw [Real.rpow_neg_one, one_mul]
  rcases le_or_gt 1 ‖z‖ with h | h
  · have : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
    have : 0 ≤ 3 * (‖z‖⁻¹ * Real.exp (-‖z‖)) := by positivity
    linarith
  · have h1 : 1 ≤ 3 * Real.exp (-‖z‖) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
      exact (Real.exp_le_exp.2 h.le).trans (by linarith [Real.exp_one_lt_three])
    have h2 : 0 ≤ ‖z‖⁻¹ := by positivity
    nlinarith

theorem norm_sub_le_of_cellAt {k : Fin 2 → ℤ} {u y : Plane} (hu : u ∈ BgMean.cellAt k)
    (hy : y ∈ BgMean.cellAt k) : ‖u - y‖ ≤ 2 := by
  refine (Basic.norm_le_two_mul (K := 1) fun i => ?_).trans (by norm_num)
  have h1 := BgMean.mem_cellAt.1 hu i
  have h2 := BgMean.mem_cellAt.1 hy i
  have a1 := Int.floor_le (u i)
  have a2 := Int.lt_floor_add_one (u i)
  have a3 := Int.floor_le (y i)
  have a4 := Int.lt_floor_add_one (y i)
  rw [h1] at a1 a2
  rw [h2] at a3 a4
  rw [PiLp.sub_apply, abs_le]
  constructor <;> linarith

/-- The integral over a cell against the value of the majorant at a point of the cell. -/
theorem exists_cell_le : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (x : Plane) (k : Fin 2 → ℤ),
    ∀ y ∈ BgMean.cellAt k,
      ∫ u in BgMean.cellAt k, ‖∇ (yukawa (r ^ 2)⁻¹) (x - u)‖ ≤ C * cellBound r (x - y) := by
  obtain ⟨C₁, hC₁, hg⟩ := exists_gradient_le
  have hI := Kernels.integrable_norm_rpow_mul_exp (a := 1) (c := 1) (by norm_num) one_pos
  set I := ∫ z : Plane, ‖z‖ ^ (-1 : ℝ) * Real.exp (-(1 * ‖z‖)) with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun z => by positivity
  refine ⟨C₁ * Real.exp 1 * (4 + 9 * I), by positivity, fun r hr x k y hy => ?_⟩
  have hr0 : 0 < r := by linarith
  have hcm := BgMean.measurableSet_cellAt k
  have hgr (z : Plane) (hz : z ≠ 0) : ‖∇ (yukawa (r ^ 2)⁻¹) z‖ ≤
      C₁ * (‖z‖⁻¹ * Real.exp (-(‖z‖ / (2 * r)))) := by
    rw [gradient_yukawa_unit hr0, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hg (r⁻¹ • z) (smul_ne_zero (by positivity) hz))
      (by positivity)).trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    field_simp
  set G : Plane → ℝ := fun u => C₁ * Real.exp 1 * cellBound r (x - y) *
    (4 + 9 * (‖x - u‖ ^ (-1 : ℝ) * Real.exp (-(1 * ‖x - u‖)))) with hG
  have hi9 : Integrable fun u => 9 * (‖x - u‖ ^ (-1 : ℝ) * Real.exp (-(1 * ‖x - u‖))) :=
    (hI.comp_sub_left x).const_mul 9
  have hi4 : IntegrableOn (fun _ : Plane => (4 : ℝ)) (BgMean.cellAt k) :=
    integrableOn_const (volume_cellAt_ne_top k)
  have hGi : IntegrableOn G (BgMean.cellAt k) := (hi4.add hi9.integrableOn).const_mul _
  have hle : ∀ᵐ u ∂volume.restrict (BgMean.cellAt k),
      ‖∇ (yukawa (r ^ 2)⁻¹) (x - u)‖ ≤ G u := by
    have hne : ∀ᵐ u : Plane, u ≠ x := by simp [ae_iff]
    filter_upwards [ae_restrict_mem hcm, ae_restrict_of_ae hne] with u hu hux
    have hd : ‖x - y‖ ≤ ‖x - u‖ + 2 := by
      rw [show x - y = (x - u) + (u - y) by abel]
      exact (norm_add_le _ _).trans (by linarith [norm_sub_le_of_cellAt hu hy])
    have hpos : 0 < ‖x - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hux.symm)
    refine (hgr _ (sub_ne_zero.2 hux.symm)).trans ?_
    have e1 : Real.exp (-(‖x - u‖ / (2 * r))) ≤
        Real.exp 1 * Real.exp (-(‖x - y‖ / (2 * r))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h5 : ‖x - y‖ / (2 * r) ≤ ‖x - u‖ / (2 * r) + 1 := by
        rw [div_add_one (by positivity)]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have e2 : ‖x - u‖⁻¹ ≤ (1 + ‖x - y‖)⁻¹ * (1 + 3 * ‖x - u‖⁻¹) := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc ‖x - u‖⁻¹ * (1 + ‖x - y‖) ≤ ‖x - u‖⁻¹ * (‖x - u‖ + 3) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by field_simp
    have e3 := inv_norm_le (x - u)
    calc _ ≤ C₁ * ((1 + ‖x - y‖)⁻¹ * (1 + 3 * ‖x - u‖⁻¹) *
          (Real.exp 1 * Real.exp (-(‖x - y‖ / (2 * r))))) := by gcongr
      _ = C₁ * Real.exp 1 * cellBound r (x - y) * (1 + 3 * ‖x - u‖⁻¹) := by
          rw [cellBound]; ring
      _ ≤ G u := by
          refine mul_le_mul_of_nonneg_left (by linarith) ?_
          have := cellBound_nonneg r (x - y)
          positivity
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  have hgi := ((Kernels.integrable_gradient_yukawa hθ).norm.comp_sub_left x).integrableOn
    (s := BgMean.cellAt k)
  refine (integral_mono_ae hgi hGi hle).trans ?_
  have hset : ∫ u in BgMean.cellAt k, 9 * (‖x - u‖ ^ (-1 : ℝ) * Real.exp (-(1 * ‖x - u‖))) ≤
      9 * I := by
    refine (setIntegral_le_integral hi9 (.of_forall fun u => by positivity)).trans (le_of_eq ?_)
    rw [integral_const_mul, hIdef,
      ← integral_sub_left_eq_self (fun z : Plane => ‖z‖ ^ (-1 : ℝ) * Real.exp (-(1 * ‖z‖)))
        volume x]
  rw [hG, integral_const_mul, integral_add hi4 hi9.integrableOn, setIntegral_const,
    volume_real_cellAt, one_smul]
  have h0 := cellBound_nonneg r (x - y)
  calc _ ≤ C₁ * Real.exp 1 * cellBound r (x - y) * (4 + 9 * I) := by gcongr
    _ = _ := by ring

/-- `§5.1`: the sum over the cells. -/
theorem exists_cell_sum : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 1 ≤ r → ∀ x : Plane,
    √(∑' k : Fin 2 → ℤ, (∫ u in {u | u - latticePoint k ∈ unitCell},
      ‖∇ (yukawa (r ^ 2)⁻¹) (x - u)‖) ^ 2) ≤ C * √(1 + Real.log r) := by
  obtain ⟨C, hC, hcell⟩ := exists_cell_le
  refine ⟨√(C ^ 2 * (2 * Real.pi * 2)), by have := Real.pi_pos; positivity, fun r hr x => ?_⟩
  have hr0 : 0 < r := by linarith
  have hlog := Real.log_nonneg hr
  have hset (k : Fin 2 → ℤ) : {u : Plane | u - latticePoint k ∈ unitCell} = BgMean.cellAt k := by
    ext u
    rw [BgMean.mem_cellAt]
    refine forall_congr' fun i => ?_
    have h : (u - latticePoint k) i = u i - (k i : ℝ) := by simp [latticePoint]
    rw [h, Int.floor_eq_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [hset]
  have hi : Integrable fun y => C ^ 2 * cellBound r (x - y) ^ 2 :=
    ((integrable_cellBound_sq hr0).comp_sub_left x).const_mul _
  have hs := hasSum_integral_iUnion (f := fun y => C ^ 2 * cellBound r (x - y) ^ 2)
    BgMean.measurableSet_cellAt BgMean.pairwise_disjoint_cellAt hi.integrableOn
  rw [BgMean.iUnion_cellAt, setIntegral_univ, integral_const_mul,
    integral_sub_left_eq_self (fun z => cellBound r z ^ 2) volume x] at hs
  have hle (k : Fin 2 → ℤ) : (∫ u in BgMean.cellAt k, ‖∇ (yukawa (r ^ 2)⁻¹) (x - u)‖) ^ 2 ≤
      ∫ y in BgMean.cellAt k, C ^ 2 * cellBound r (x - y) ^ 2 := by
    set a := ∫ u in BgMean.cellAt k, ‖∇ (yukawa (r ^ 2)⁻¹) (x - u)‖
    have ha : 0 ≤ a := integral_nonneg fun _ => norm_nonneg _
    have h1 : ∫ _ in BgMean.cellAt k, a ^ 2 = a ^ 2 := by
      rw [setIntegral_const, volume_real_cellAt, one_smul]
    rw [← h1]
    refine setIntegral_mono_on (integrableOn_const (volume_cellAt_ne_top k)) hi.integrableOn
      (BgMean.measurableSet_cellAt k) fun y hy => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ ha (hcell r hr x k y hy) 2
  rw [← Real.sqrt_mul (by have := Real.pi_pos; positivity)]
  refine Real.sqrt_le_sqrt ?_
  have hsum : Summable fun k => (∫ u in BgMean.cellAt k, ‖∇ (yukawa (r ^ 2)⁻¹) (x - u)‖) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hs.summable
  refine (hsum.tsum_le_tsum hle hs.summable).trans ?_
  rw [hs.tsum_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((integral_cellBound_sq_le hr).trans ?_) (sq_nonneg _)
  nlinarith [mul_nonneg Real.pi_pos.le hlog]

end PlanarDrift.SmallA
