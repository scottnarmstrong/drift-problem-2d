module

public import PlanarDrift.Statements.Flow.Space
public import PlanarDrift.Proofs.Bg.FracNorms.Cells
public import PlanarDrift.Proofs.Elliptic.Norms.Gradient
public import PlanarDrift.Proofs.Flow.Space.Basic

/-! `Flow.SpaceFinite.Stmt` (`b.s7.localspace`, §7.1): the inclusion of `H^{9/10}(U)` in
`L²(U)` is the limit in norm of the averages over the cells of generation `k`, with the rate
`3^{-9k/10}` of `TK.NormsGradient.Stmt`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.FlowSpace

variable {l : ℝ}

private theorem cell_ne_top (hl : 0 < l) (k : ℕ) (K : Fin 2 → Fin (3 ^ k)) :
    squareMeasure 0 l (cell 0 l k K) ≠ ∞ := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := 0) hl
  exact measure_ne_top _ _

/-- The indicator function of a cell. -/
private noncomputable def cellOne (hl : 0 < l) (k : ℕ) (K : Fin 2 → Fin (3 ^ k)) :
    Lp ℝ 2 (squareMeasure 0 l) :=
  indicatorConstLp 2 (FracNorms.measurableSet_cell k K) (cell_ne_top hl k K) 1

private noncomputable def cellFun (hl : 0 < l) (k : ℕ) (K : Fin 2 → Fin (3 ^ k)) :
    LocalSpace l →L[ℝ] ℝ :=
  ((9 : ℝ) ^ k) • (innerSL ℝ (cellOne hl k K)).comp (LocalSpace.toLp l)

private theorem cellFun_apply (hl : 0 < l) (k : ℕ) (K : Fin 2 → Fin (3 ^ k)) (w : LocalSpace l) :
    cellFun hl k K w = ⨍ x in cell 0 l k K, LocalSpace.toLp l w x := by
  have h1 : cellFun hl k K w = 9 ^ k * ∫ x in cell 0 l k K, LocalSpace.toLp l w x
      ∂squareMeasure 0 l := by
    change (9 : ℝ) ^ k * ⟪cellOne hl k K, LocalSpace.toLp l w⟫ = _
    rw [cellOne, L2.inner_indicatorConstLp_one]
  have hc := FracNorms.cell_subset Bg.Cells.proof hl k K (z := 0)
  rw [h1]
  generalize (LocalSpace.toLp l w : Plane → ℝ) = g
  rw [Triadic.squareMeasure_eq_smul 0 hl, Measure.restrict_smul,
    Measure.restrict_restrict_of_subset hc, integral_smul_measure, setAverage_eq,
    FracNorms.volume_real_cell Bg.Cells.proof hl, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]
  field_simp

private noncomputable def cellOp (hl : 0 < l) (k : ℕ) :
    LocalSpace l →L[ℝ] Lp ℝ 2 (squareMeasure 0 l) :=
  ∑ K, (cellFun hl k K).smulRight (cellOne hl k K)

private theorem cellOp_ae (hl : 0 < l) (k : ℕ) (w : LocalSpace l) :
    cellOp hl k w =ᵐ[squareMeasure 0 l] cellMean 0 l k (LocalSpace.toLp l w) := by
  have h1 : cellOp hl k w = ∑ K, cellFun hl k K w • cellOne hl k K := by
    simp [cellOp]
  have h2 := Lp.coeFn_finsetSum Finset.univ fun K => cellFun hl k K w • cellOne hl k K
  have h3 : ∀ᵐ x ∂squareMeasure 0 l, ∀ K, (cellFun hl k K w • cellOne hl k K :
      Lp ℝ 2 (squareMeasure 0 l)) x = (cell 0 l k K).indicator
        (fun _ => ⨍ y in cell 0 l k K, LocalSpace.toLp l w y) x := by
    refine ae_all_iff.2 fun K => ?_
    filter_upwards [Lp.coeFn_smul (cellFun hl k K w) (cellOne hl k K),
      indicatorConstLp_coeFn (p := 2) (hs := FracNorms.measurableSet_cell k K)
        (hμs := cell_ne_top hl k K) (c := (1 : ℝ))] with x hx hx2
    rw [hx, Pi.smul_apply, cellOne, hx2, cellFun_apply]
    by_cases h : x ∈ cell 0 l k K <;> simp [h]
  rw [h1]
  filter_upwards [h2, h3] with x a b
  rw [a, Finset.sum_apply, cellMean]
  exact Finset.sum_congr rfl fun K _ => b K

private theorem norm_cellOp_sub_le {C : ℝ} (hC : 0 < C) (hl : 0 < l)
    (hN : ∀ (v : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare 0 l) v p → ∀ i : ℕ,
      avgNorm 2 0 l (fun x => v x - cellMean 0 l i v x) ≤
        ENNReal.ofReal (C * l * 3 ^ (-((1 - 1 / 10) * i) : ℝ)) * negNorm (1 / 10) 0 l p) (k : ℕ) :
    ‖cellOp hl k - LocalSpace.toLp l‖ ≤ C * 3 ^ (-((1 - 1 / 10) * k) : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  induction w using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih v =>
    obtain ⟨⟨f, p⟩, h'⟩ := v
    have h : IsH1 (openSquare 0 l) f p := h'
    change ‖(cellOp hl k - LocalSpace.toLp l) (LocalSpace.ofH1 h)‖ ≤ _ * ‖LocalSpace.ofH1 h‖
    have hf := LocalSpace.toLp_ofH1 h
    have hfa := (LocalSpace.memLp_squareMeasure h.memLp).coeFn_toLp
    rw [← hf] at hfa
    have h1 := cellOp_ae hl k (LocalSpace.ofH1 h)
    rw [Norms.cellMean_congr hl k ((ae_square_iff hl).1 hfa)] at h1
    have h2 : ⇑((cellOp hl k - LocalSpace.toLp l) (LocalSpace.ofH1 h)) =ᵐ[squareMeasure 0 l]
        fun x => -(f x - cellMean 0 l k f x) := by
      rw [sub_apply]
      filter_upwards [Lp.coeFn_sub (cellOp hl k (LocalSpace.ofH1 h))
        (LocalSpace.toLp l (LocalSpace.ofH1 h)), h1, hfa] with x a b c
      rw [a, Pi.sub_apply, b, c]
      ring
    rw [Lp.norm_def, eLpNorm_congr_ae h2, LocalSpace.norm_ofH1]
    have h3 : eLpNorm (fun x => -(f x - cellMean 0 l k f x)) 2 (squareMeasure 0 l) =
        avgNorm 2 0 l (fun x => f x - cellMean 0 l k f x) := eLpNorm_neg _ _ _
    rw [h3]
    have h4 : avgNorm 2 0 l (fun x => f x - cellMean 0 l k f x) ≤
        ENNReal.ofReal (C * 3 ^ (-((1 - 1 / 10) * k) : ℝ)) * funNorm (1 / 10) 0 l f p := by
      refine (hN f p h k).trans ?_
      rw [show C * l * 3 ^ (-((1 - 1 / 10) * k) : ℝ) = C * 3 ^ (-((1 - 1 / 10) * k) : ℝ) * l by
        ring, ENNReal.ofReal_mul (by positivity), mul_assoc]
      gcongr
      exact le_add_self
    have h5 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (LocalSpace.funNorm_ne_top h)) h4
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h5

end PlanarDrift.FlowSpace

namespace PlanarDrift

open FlowSpace in
theorem Flow.SpaceFinite.proof : Flow.SpaceFinite.Stmt := by
  intro ℓ hℓ
  obtain ⟨C, hC, hN⟩ := TK.NormsGradient.proof (1 / 10) (by norm_num) (by norm_num)
  have hN' := norm_cellOp_sub_le hC hℓ fun v p h i => (hN 0 ℓ hℓ v p h).1 i
  let e (k : ℕ) := (Fintype.equivFin (Fin 2 → Fin (3 ^ k))).symm
  refine ⟨fun k => Fintype.card (Fin 2 → Fin (3 ^ k)), fun k i => cellFun hℓ k (e k i),
    fun k i => cellOne hℓ k (e k i), ?_⟩
  have h1 (k : ℕ) : ∑ i, (cellFun hℓ k (e k i)).smulRight (cellOne hℓ k (e k i)) =
      cellOp hℓ k :=
    Equiv.sum_comp (e k) fun K => (cellFun hℓ k K).smulRight (cellOne hℓ k K)
  simp only [h1]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hN' ?_)
  have h2 : Tendsto (fun k : ℕ => C * ((3 : ℝ) ^ (-(1 - 1 / 10) : ℝ)) ^ k) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).const_mul C
  rw [mul_zero] at h2
  refine h2.congr fun k => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul]

end PlanarDrift
