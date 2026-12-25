module

public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Bg.Triadic.Averages
public import PlanarDrift.Proofs.Bg.Triadic.CellMean
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! For the target `Bg.DirichletInverse` (Theorem C, §13.3): the embedding of `H¹₀(U)` in
`L²(U)` is compact for every bounded open set `U`. The extension by zero is close in `L²` to its
averages over the cells of a square which contains `U`, by Poincaré's inequality in the cells; so
the embedding is a limit of operators of finite rank. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.DirichletInverse

open Spaces

/-- Poincaré's inequality in the cells of generation `i`. -/
theorem exists_integral_sub_cellMean_le : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l →
    ∀ (u : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z l) u p → ∀ i : ℕ,
      ∫ x in openSquare z l, (u x - cellMean z l i u x) ^ 2 ≤
        C * (l / 3 ^ i) ^ 2 * ∫ x in openSquare z l, ‖p x‖ ^ 2 := by
  obtain ⟨C, hC, hP⟩ := Bg.Poincare.proof
  refine ⟨C, hC, fun z l hl u p h i => ?_⟩
  have hm := (Bg.CellMean.proof ℝ z l u u hl h.memLp h.memLp).2.1 i
  have i1 : IntegrableOn (fun x => (u x - cellMean z l i u x) ^ 2) (openSquare z l) :=
    (h.memLp.sub hm.1).integrable_sq
  have i2 : IntegrableOn (fun x => ‖p x‖ ^ 2) (openSquare z l) :=
    h.gradMemLp.integrable_norm_pow two_ne_zero
  rw [Triadic.setIntegral_eq_sum_cells hl i i1, Triadic.setIntegral_eq_sum_cells hl i i2,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun K _ => ?_
  have hK := Bg.H1Restrict.proof _ _ (isOpen_openSquare _ _)
    (Triadic.cell_subset hl.le K) u p h
  refine le_of_eq_of_le ?_ ((hP (subCentre z l (3 ^ i) K) (l / 3 ^ i) (by positivity) u p).2 hK)
  refine setIntegral_congr_fun (isOpen_openSquare _ _).measurableSet fun x hx => ?_
  simp only [Triadic.cellMean_of_mem hl.le u hx]
  rfl

/-- An operator which is close to a space of finite dimension at each scale is compact. -/
theorem isCompactOperator_of_approx {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (J : H →L[ℝ] E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ V : Submodule ℝ E, FiniteDimensional ℝ V ∧
      ∀ x, ∃ v ∈ V, ‖J x - v‖ ≤ ε * ‖x‖) : IsCompactOperator J := by
  choose V hV hv using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hc : ∀ n, IsCompactOperator ((V n).starProjection.comp J) := fun n => by
    have h1 : IsCompactOperator ((V n).orthogonalProjectionOnto.comp J) :=
      isCompactOperator_of_locallyCompactSpace_dom
        ((V n).orthogonalProjectionOnto.comp J)
    exact h1.clm_comp (V n).subtypeL
  refine isCompactOperator_of_tendsto (F := fun n => (V n).starProjection.comp J) (l := atTop)
    ?_ (Eventually.of_forall hc)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  obtain ⟨v, hvV, hvx⟩ := hv n x
  refine le_trans ?_ hvx
  rw [sub_apply, norm_sub_rev]
  change ‖J x - (V n).starProjection (J x)‖ ≤ _
  rw [(V n).starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨v, hvV⟩ : V n)

/-- The functions which are constant on finitely many sets form a space of finite dimension. -/
theorem exists_finiteDimensional_span {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} [IsFiniteMeasure μ] {E : ι → Set α} (hE : ∀ K, MeasurableSet (E K)) :
    ∃ V : Submodule ℝ (Lp ℝ 2 μ), FiniteDimensional ℝ V ∧ ∀ a : ι → ℝ,
      ∃ v ∈ V, v =ᵐ[μ] fun x => ∑ K, (E K).indicator (fun _ => a K) x := by
  have hI : ∀ K, MemLp ((E K).indicator fun _ => (1 : ℝ)) 2 μ :=
    fun K => (memLp_const 1).indicator (hE K)
  refine ⟨Submodule.span ℝ (range fun K => (hI K).toLp _),
    FiniteDimensional.span_of_finite ℝ (finite_range _), fun a => ?_⟩
  refine ⟨∑ K, a K • (hI K).toLp _, Submodule.sum_mem _ fun K _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨K, rfl⟩), ?_⟩
  have h1 : ∀ᵐ y ∂μ, ∀ K, (a K • (hI K).toLp _ : Lp ℝ 2 μ) y =
      (E K).indicator (fun _ => a K) y := by
    refine ae_all_iff.2 fun K => ?_
    filter_upwards [Lp.coeFn_smul (a K) ((hI K).toLp _), (hI K).coeFn_toLp] with y h2 h3
    rw [h2, Pi.smul_apply, h3]
    by_cases hy : y ∈ E K <;> simp [hy]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun K => a K • (hI K).toLp _, h1] with y h2 h3
  rw [h2, Finset.sum_apply]
  exact Finset.sum_congr rfl fun K _ => h3 K

/-- A function in `H¹₀(U)`, extended by zero, is close to its averages over the cells. -/
theorem integral_sub_cellMean_le {C : ℝ} (hP : ∀ (z : Plane) (l : ℝ), 0 < l →
      ∀ (u : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z l) u p → ∀ i : ℕ,
        ∫ x in openSquare z l, (u x - cellMean z l i u x) ^ 2 ≤
          C * (l / 3 ^ i) ^ 2 * ∫ x in openSquare z l, ‖p x‖ ^ 2)
    {U : Set Plane} (hU : IsOpen U) {l : ℝ} (hl : 0 < l) (hUl : U ⊆ openSquare 0 l)
    {w : Plane → ℝ} {r : Plane → Plane} (h : IsH10 U w r) (i : ℕ) :
    ∫ x in U, (w x - cellMean 0 l i (U.indicator w) x) ^ 2 ≤
      C * (l / 3 ^ i) ^ 2 * ∫ x in U, ‖r x‖ ^ 2 := by
  have he := h.extend hU (isOpen_openSquare 0 l) hUl
  have hm := (Bg.CellMean.proof ℝ 0 l _ _ hl he.memLp he.memLp).2.1 i
  have e2 : ∫ y in openSquare 0 l, ‖U.indicator r y‖ ^ 2 = ∫ x in U, ‖r x‖ ^ 2 := by
    have e : (fun y => ‖U.indicator r y‖ ^ 2) = U.indicator fun y => ‖r y‖ ^ 2 := by
      funext y
      by_cases hy : y ∈ U <;> simp [hy]
    rw [e, setIntegral_indicator hU.measurableSet, inter_eq_self_of_subset_right hUl]
  calc _ = ∫ y in U, (U.indicator w y - cellMean 0 l i (U.indicator w) y) ^ 2 :=
        setIntegral_congr_fun hU.measurableSet fun y hy => by simp only [indicator_of_mem hy]
    _ ≤ ∫ y in openSquare 0 l, (U.indicator w y - cellMean 0 l i (U.indicator w) y) ^ 2 :=
        setIntegral_mono_set (he.memLp.sub hm.1).integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _) hUl.eventuallyLE
    _ ≤ _ := e2 ▸ hP 0 l hl _ _ he.toIsH1 i

/-- The projection to the function is compact, for a space `H` which represents the pairs of
`H¹₀(U)` through the projections `P₁`, `P₂`. -/
theorem isCompactOperator_of_isH10 {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P₁ : H →L[ℝ] Lp ℝ 2 (volume.restrict U)) (P₂ : H →L[ℝ] Lp Plane 2 (volume.restrict U))
    (hH : ∀ x, IsH10 U (P₁ x) (P₂ x)) (hnorm : ∀ x, ‖x‖ ^ 2 = ‖P₁ x‖ ^ 2 + ‖P₂ x‖ ^ 2) :
    IsCompactOperator P₁ := by
  obtain ⟨C, hC, hP⟩ := exists_integral_sub_cellMean_le
  obtain ⟨l, hl, hUl⟩ := exists_subset_openSquare hb
  have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  refine isCompactOperator_of_approx _ fun ε hε => ?_
  obtain ⟨i, hi⟩ : ∃ i : ℕ, √C * (l / 3 ^ i) ≤ ε := by
    have h1 : Tendsto (fun i : ℕ => √C * (l * (1 / 3 : ℝ) ^ i)) atTop (𝓝 (√C * (l * 0))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul l).const_mul _
    rw [mul_zero, mul_zero] at h1
    obtain ⟨i, hi⟩ := (h1.eventually_le_const hε).exists
    refine ⟨i, le_of_eq_of_le ?_ hi⟩
    rw [one_div, inv_pow, div_eq_mul_inv]
  obtain ⟨V, hV, hVa⟩ := exists_finiteDimensional_span (μ := volume.restrict U)
    (E := cell 0 l i) (fun K => Triadic.measurableSet_cell K)
  refine ⟨V, hV, fun x => ?_⟩
  have h3 := integral_sub_cellMean_le hP hU hl hUl (hH x) i
  obtain ⟨v, hvV, hv⟩ := hVa fun K => ⨍ y in cell 0 l i K, U.indicator (P₁ x) y
  refine ⟨v, hvV, ?_⟩
  have e1 := norm_toLp_sq (Lp.memLp (P₁ x - v))
  have e2 := norm_toLp_sq (Lp.memLp (P₂ x))
  rw [Lp.toLp_coeFn] at e1 e2
  have e3 : ∫ y in U, ‖(P₁ x - v) y‖ ^ 2 = ∫ y in U, (P₁ x y -
      cellMean 0 l i (U.indicator (P₁ x)) y) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (P₁ x) v, hv] with y h4 h5
    rw [h4, Pi.sub_apply, h5, Real.norm_eq_abs, sq_abs, cellMean]
  rw [← e3, ← e1, ← e2] at h3
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h3.trans ?_)
  have h6 : C * (l / 3 ^ i) ^ 2 ≤ ε ^ 2 := by
    rw [← Real.sq_sqrt hC.le, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hi 2
  have h7 : ‖P₂ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hnorm]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [mul_pow]
  exact mul_le_mul h6 h7 (sq_nonneg _) (sq_nonneg _)

end PlanarDrift.DirichletInverse
