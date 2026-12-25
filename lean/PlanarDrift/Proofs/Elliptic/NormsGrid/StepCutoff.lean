module

public import PlanarDrift.Statements.Elliptic.NormsGrid
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Frac
public import PlanarDrift.Proofs.Bg.Elementary.Cutoff
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Proof of `TK.StepCutoff.Stmt` (`b.hs.steps`, the cut-off, §6.1 and §6.3): the function which
is constant on the cells of generation `i` is multiplied in each cell by the cutoff function of
`Bg.Cutoff`, which is `1` on the concentric square of side `(1 - t) 3^{-i} l`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

open NormsGrid

theorem TK.StepCutoff.proof : TK.StepCutoff.Stmt := by
  obtain ⟨Cθ, hθ⟩ := Bg.Cutoff.proof
  set D : ℝ := max (Cθ 1) 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  refine ⟨2 * D, by positivity, fun z l hl i t ht ht1 g hg => ?_⟩
  set h : ℝ := l / 3 ^ i with hh
  have hh0 : 0 < h := side_pos hl i
  set a : ℝ := (1 - t) * h with ha
  have ha0 : 0 ≤ a := mul_nonneg (by linarith) hh0.le
  have hah : a < h := by rw [ha]; nlinarith
  have hha : h - a = t * h := by rw [ha]; ring
  choose θ hθtest hθ01 hθ1 hθd using fun k : Idx i => hθ (subCentre z l (3 ^ i) k) a h ha0 hah
  set v : Idx i → ℝ := fun k => ⨍ y in cell z l i k, g y with hv
  set φ : Plane → ℝ := fun x => ∑ k, v k * θ k x with hφ
  have hθsub : ∀ k, tsupport (θ k) ⊆ cell z l i k := fun k => (hθtest k).support
  have hθdiff : ∀ k x, DifferentiableAt ℝ (θ k) x := fun k x =>
    ((hθtest k).contDiff.differentiable (by simp)).differentiableAt
  have htest : IsTest (openSquare z l) φ := by
    refine ⟨ContDiff.sum fun k _ => contDiff_const.mul (hθtest k).contDiff, ?_, ?_⟩
    · have e : φ = ∑ k, fun x => v k * θ k x := by
        funext x
        rw [Finset.sum_apply]
      rw [e]
      exact Finset.sum_induction _ HasCompactSupport (fun _ _ hf hg => hf.add hg)
        HasCompactSupport.zero fun k _ => (hθtest k).compact.mul_left
    · have hK : IsClosed (⋃ k, tsupport (θ k)) :=
        isClosed_iUnion_of_finite fun k => isClosed_tsupport _
      refine (closure_minimal (fun x hx => ?_) hK).trans
        (iUnion_subset fun k => (hθsub k).trans (cell_subset hl k))
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact mem_iUnion.2 ⟨k, subset_tsupport _ (right_ne_zero_of_mul hk)⟩
  -- on a cell only one term remains
  have hzero : ∀ k k' : Idx i, k' ≠ k → ∀ x ∈ cell z l i k, x ∉ tsupport (θ k') :=
    fun k k' hne x hx hx' =>
      Set.disjoint_left.1 (cell_disjoint hl hne) (hθsub k' hx') hx
  have hφcell : ∀ k : Idx i, ∀ x ∈ cell z l i k, φ x = v k * θ k x := by
    intro k x hx
    refine Finset.sum_eq_single k (fun k' _ hne => ?_) fun h => absurd (Finset.mem_univ k) h
    rw [image_eq_zero_of_notMem_tsupport (hzero k k' hne x hx), mul_zero]
  have hgrad : ∀ k : Idx i, ∀ x ∈ cell z l i k, ‖∇ φ x‖ = |v k| * ‖fderiv ℝ (θ k) x‖ := by
    intro k x hx
    have e : φ =ᶠ[𝓝 x] fun y => v k * θ k y :=
      Filter.eventuallyEq_of_mem ((Norms.isOpen_openSquare _ _).mem_nhds hx) (hφcell k)
    rw [gradient, LinearIsometryEquiv.norm_map, e.fderiv_eq, fderiv_const_mul (hθdiff k x),
      norm_smul, Real.norm_eq_abs]
  -- the inner squares
  set core : Idx i → Set Plane := fun k => openSquare (subCentre z l (3 ^ i) k) a with hcore
  have hcoresub : ∀ k, core k ⊆ cell z l i k := fun k x hx d => (hx d).trans_le (by linarith)
  have hcollar : ∀ k : Idx i, volume (cell z l i k \ core k) ≤
      ENNReal.ofReal (2 * t) * volume (cell z l i k) := by
    intro k
    change volume (openSquare _ h \ openSquare _ a) ≤ _ * volume (openSquare _ h)
    have hs : openSquare (subCentre z l (3 ^ i) k) a ⊆ openSquare (subCentre z l (3 ^ i) k) h :=
      hcoresub k
    rw [measure_sdiff hs (measurableSet_openSquare _ _).nullMeasurableSet
      (Spaces.volume_openSquare_ne_top _ _), Hoelder.volume_openSquare, Hoelder.volume_openSquare,
      ← ENNReal.ofReal_pow hh0.le, ← ENNReal.ofReal_pow ha0,
      ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : h ^ 2 - a ^ 2 = (2 * t - t ^ 2) * h ^ 2 := by rw [ha]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg h)
  have hinner : ∀ k : Idx i, ∀ x ∈ core k, θ k x = 1 ∧ fderiv ℝ (θ k) x = 0 := by
    intro k x hx
    have h1 : ∀ y ∈ core k, θ k y = 1 := fun y hy => hθ1 k y fun d => (hy d).le
    refine ⟨h1 x hx, ?_⟩
    have e : θ k =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      Filter.eventuallyEq_of_mem ((Norms.isOpen_openSquare _ _).mem_nhds hx) h1
    rw [e.fderiv_eq, fderiv_fun_const]
    rfl
  -- a bound on the cells which vanishes on the inner squares
  have main : ∀ (u : Plane → ℝ) (w : Plane → Plane) (c : ℝ), 0 ≤ c →
      (∀ k : Idx i, ∀ x ∈ cell z l i k, ‖w x‖ ≤ c * ‖v k‖) →
      (∀ k : Idx i, ∀ x ∈ core k, w x = 0) →
      ∫⁻ x in openSquare z l, ‖w x‖ₑ ^ 2 ≤
        ENNReal.ofReal c ^ 2 * ENNReal.ofReal (2 * t) *
          ∫⁻ x in openSquare z l, ‖cellMean z l i g x‖ₑ ^ 2 := by
    intro _ w c hc hbound hvan
    rw [setLIntegral_eq_sum hl i, setLIntegral_eq_sum hl i, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : ∫⁻ x in cell z l i k, ‖cellMean z l i g x‖ₑ ^ 2 =
        ‖v k‖ₑ ^ 2 * volume (cell z l i k) := by
      rw [← setLIntegral_const]
      refine setLIntegral_congr_fun (measurableSet_cell k) fun x hx => ?_
      simp only [cellMean_of_mem hl g hx, hv]
    have h2 : ∫⁻ x in cell z l i k, ‖w x‖ₑ ^ 2 ≤
        (ENNReal.ofReal c * ‖v k‖ₑ) ^ 2 * volume (cell z l i k \ core k) := by
      have h3 : ∫⁻ x in cell z l i k, ‖w x‖ₑ ^ 2 ≤ ∫⁻ x in cell z l i k,
          (cell z l i k \ core k).indicator
            (fun _ => (ENNReal.ofReal c * ‖v k‖ₑ) ^ 2) x := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (measurableSet_cell k)] with x hx
        by_cases hxc : x ∈ core k
        · simp [hvan k x hxc]
        · rw [indicator_of_mem (show x ∈ cell z l i k \ core k from ⟨hx, hxc⟩)]
          refine pow_le_pow_left' ?_ 2
          rw [← ofReal_norm, ← ofReal_norm (v k), ← ENNReal.ofReal_mul hc]
          exact ENNReal.ofReal_le_ofReal (hbound k x hx)
      refine h3.trans ((setLIntegral_le_lintegral _ _).trans_eq ?_)
      exact lintegral_indicator_const
        ((measurableSet_cell k).diff (measurableSet_openSquare _ _)) _
    refine h2.trans ((mul_le_mul' le_rfl (hcollar k)).trans_eq ?_)
    rw [h1]
    ring
  have hstep : MemLp (cellMean z l i g) 2 (volume.restrict (openSquare z l)) :=
    memLp_cellMean _ _ _ _ _ _
  have hcm : avgNorm 2 z l (cellMean z l i g) ≤ avgNorm 2 z l g := avgNorm_cellMean_le hl i hg
  have hφm : MemLp φ 2 (volume.restrict (openSquare z l)) :=
    (htest.contDiff.continuous.memLp_of_hasCompactSupport htest.compact).restrict _
  have hgφ : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      (htest.contDiff.continuous_fderiv (by simp))
  have concl : ∀ (w : Plane → Plane) (c : ℝ), 0 ≤ c →
      AEStronglyMeasurable w (volume.restrict (openSquare z l)) →
      (∀ k : Idx i, ∀ x ∈ cell z l i k, ‖w x‖ ≤ c * ‖v k‖) →
      (∀ k : Idx i, ∀ x ∈ core k, w x = 0) →
      avgNorm 2 z l w ≤ ENNReal.ofReal (c * √(2 * t)) * avgNorm 2 z l g := by
    intro w c hc hw hb hvan
    have h4 := main φ w c hc hb hvan
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    have h5 : avgNorm 2 z l w ^ 2 ≤ ENNReal.ofReal c ^ 2 * ENNReal.ofReal (2 * t) *
        avgNorm 2 z l (cellMean z l i g) ^ 2 := by
      rw [avgNorm_sq (aesm_squareMeasure hw),
        avgNorm_sq (aesm_squareMeasure hstep.aestronglyMeasurable), lintegral_squareMeasure,
        lintegral_squareMeasure]
      exact (mul_le_mul' le_rfl h4).trans_eq (by ring)
    refine h5.trans ?_
    have e : ENNReal.ofReal (c * √(2 * t)) ^ 2 =
        ENNReal.ofReal c ^ 2 * ENNReal.ofReal (2 * t) := by
      rw [ENNReal.ofReal_mul hc, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    rw [mul_pow, e]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hcm 2)
  have hsq2 : √(2 * t) ≤ 2 * √t := by
    rw [Real.sqrt_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_iff]
    norm_num
  refine ⟨φ, htest, ?_, ?_⟩
  · -- the distance from the step function
    set e : ℝ → Plane := fun r => WithLp.toLp 2 ![r, 0] with he
    have hen : ∀ r, ‖e r‖ = |r| := fun r => by
      simp [he, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
    set u : Plane → ℝ := fun x => cellMean z l i g x - φ x with hu
    have hum : AEStronglyMeasurable u (volume.restrict (openSquare z l)) :=
      (hstep.sub hφm).aestronglyMeasurable
    have huval : ∀ k : Idx i, ∀ x ∈ cell z l i k, u x = v k * (1 - θ k x) := by
      intro k x hx
      rw [hu]
      simp only [cellMean_of_mem hl g hx, hφcell k x hx, hv]
      ring
    have he0 : e 0 = 0 := by
      ext d
      fin_cases d <;> simp [he]
    have hec : Continuous e := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun d => ?_)
      fin_cases d
      · exact continuous_id
      · exact continuous_const
    have h6 := concl (fun x => e (u x)) 1 zero_le_one
      (hec.comp_aestronglyMeasurable hum) (fun k x hx => by
        rw [hen, huval k x hx, abs_mul, Real.norm_eq_abs, one_mul]
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        rw [abs_le]
        constructor <;> linarith [(hθ01 k x).1, (hθ01 k x).2])
      (fun k x hx => by
        rw [huval k x (hcoresub k hx), (hinner k x hx).1, sub_self, mul_zero, he0])
    have h7 : avgNorm 2 z l u = avgNorm 2 z l (fun x => e (u x)) :=
      eLpNorm_congr_enorm_ae (aesm_squareMeasure hum)
        (aesm_squareMeasure (hec.comp_aestronglyMeasurable hum))
        (.of_forall fun x => by rw [← ofReal_norm, ← ofReal_norm (e (u x)), hen,
          Real.norm_eq_abs])
    rw [h7]
    refine h6.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    rw [one_mul]
    refine hsq2.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · have hc : 0 ≤ D / (t * h) := by positivity
    have h6 := concl (∇ φ) (D / (t * h)) hc hgφ.aestronglyMeasurable (fun k x hx => by
        rw [hgrad k x hx, Real.norm_eq_abs, mul_comm (D / (t * h))]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← norm_iteratedFDeriv_one]
        refine (hθd k 1 x).trans ?_
        rw [pow_one, hha]
        exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      (fun k x hx => by
        rw [← norm_eq_zero, hgrad k x (hcoresub k hx), (hinner k x hx).2, norm_zero, mul_zero])
    refine h6.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    refine (mul_le_mul_of_nonneg_left hsq2 hc).trans_eq ?_
    have hst : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    have htt : √t ^ 2 = t := Real.sq_sqrt ht.le
    rw [hh]
    field_simp
    rw [htt]

end PlanarDrift
