module

public import PlanarDrift.Statements.Elliptic.NormsGrid
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Frac

/-! Proofs of `TK.CellSum.Stmt` ((6.16), §6.3), `TK.CellMeanNorm.Stmt` (the inner sum of
(6.17), §6.3), `TK.Averages.Stmt` ((6.17), §6.3) and `TK.PosOfDecay.Stmt`
(`u.TK.weaknorms`). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

open NormsGrid

theorem TK.CellSum.proof : TK.CellSum.Stmt := by
  intro E _ _ _ s z l hl i g
  rcases eq_or_ne (fracSq s z l g) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      positivity)]
    exact le_top
  have hg := memLp_of_fracSq_ne_top hl htop
  set a : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((3 : ℝ) ^ (2 * s * n)) *
    avgNorm 2 z l (fun x => g x - cellMean z l n g x) ^ 2 with ha
  have hcells : ∀ j : ℕ, ∑ k : Idx i, avgNorm 2 (subCentre z l (3 ^ i) k) (l / 3 ^ i)
      (fun x => g x - cellMean (subCentre z l (3 ^ i) k) (l / 3 ^ i) j g x) ^ 2 =
        (9 : ℝ≥0∞) ^ i * avgNorm 2 z l (fun x => g x - cellMean z l (i + j) g x) ^ 2 := by
    intro j
    have hm : MemLp (fun x => g x - cellMean z l (i + j) g x) 2
        (volume.restrict (openSquare z l)) := hg.sub (memLp_cellMean _ _ _ _ _ _)
    rw [avgNorm_sq (aesm_squareMeasure hm.aestronglyMeasurable), lintegral_eq_sum_cells hl i,
      ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ (by norm_num))
        (ENNReal.pow_ne_top (by simp)), one_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hae : (fun x => g x - cellMean (subCentre z l (3 ^ i) k) (l / 3 ^ i) j g x)
        =ᵐ[squareMeasure (subCentre z l (3 ^ i) k) (l / 3 ^ i)]
          fun x => g x - cellMean z l (i + j) g x :=
      Measure.ae_smul_measure ((cellMean_sub_ae hl i j k g).mono fun x hx => by
        simp only [hx]) _
    rw [avgNorm, eLpNorm_congr_ae hae, ← avgNorm, avgNorm_sq (aesm_squareMeasure
      (hm.aestronglyMeasurable.mono_measure (Measure.restrict_mono (cell_subset hl k) le_rfl)))]
  have hw : ∀ j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * j)) * (9 : ℝ≥0∞) ^ i *
      avgNorm 2 z l (fun x => g x - cellMean z l (i + j) g x) ^ 2 =
        ENNReal.ofReal ((9 : ℝ) ^ ((1 - s) * i)) * a (i + j) := by
    intro j
    have h9 : (9 : ℝ≥0∞) ^ i = ENNReal.ofReal ((9 : ℝ) ^ i) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have e : (3 : ℝ) ^ (2 * s * j) * (9 : ℝ) ^ i =
        (9 : ℝ) ^ ((1 - s) * i) * (3 : ℝ) ^ (2 * s * (i + j : ℕ)) := by
      have h93 : ∀ x : ℝ, (9 : ℝ) ^ x = (3 : ℝ) ^ (2 * x) := fun x => by
        rw [Real.rpow_mul (by norm_num), Real.rpow_two]
        norm_num
      rw [← Real.rpow_natCast 9, h93, h93, ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    rw [h9, ha, ← ENNReal.ofReal_mul (by positivity), e, ENNReal.ofReal_mul (by positivity),
      mul_assoc]
  calc ∑ k : Idx i, fracSq s (subCentre z l (3 ^ i) k) (l / 3 ^ i) g
      = ∑' j : ℕ, ∑ k : Idx i, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * j)) *
          avgNorm 2 (subCentre z l (3 ^ i) k) (l / 3 ^ i)
            (fun x => g x - cellMean (subCentre z l (3 ^ i) k) (l / 3 ^ i) j g x) ^ 2 :=
        (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
    _ = ∑' j : ℕ, ENNReal.ofReal ((9 : ℝ) ^ ((1 - s) * i)) * a (i + j) := by
        refine tsum_congr fun j => ?_
        rw [← Finset.mul_sum, hcells, ← mul_assoc, hw]
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl
          (ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective i) a)

theorem TK.CellMeanNorm.proof : TK.CellMeanNorm.Stmt := by
  intro E _ _ _ z l hl i G
  rw [avgNorm_sq (stronglyMeasurable_cellMean z l i G).aestronglyMeasurable,
    lintegral_eq_sum_cells hl i, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs := side_pos hl i
  have := Norms.isProbabilityMeasure_squareMeasure (z := subCentre z l (3 ^ i) k) hs
  rw [lintegral_congr_ae (g := fun _ => ‖⨍ x in cell z l i k, G x‖ₑ ^ 2), lintegral_const,
    measure_univ, mul_one]
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_mem (measurableSet_openSquare _ _)] with x hx
  rw [cellMean_of_mem (k := k) hl G hx]

theorem TK.Averages.proof : TK.Averages.Stmt := by
  intro s hs
  refine ⟨(3 : ℝ) ^ s, by positivity, fun E _ _ _ z l hl G hG => ?_⟩
  set w : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal ((3 : ℝ) ^ (-(s * i))) *
    avgNorm 2 z l (cellMean z l i G) with hw
  set c : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ s) with hc
  have hc1 : 1 ≤ c := ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by norm_num) hs.le)
  refine iSup_le fun Ψ => iSup_le fun hΨ => iSup_le fun h1 => ?_
  rw [Norms.setAverage_eq_integral]
  have havg : avgNorm 2 z l Ψ ≤ 1 := (Norms.avgNorm_le_posNorm s Ψ).trans h1
  have hfrac : fracSq s z l Ψ ≤ 1 := by
    have h := pow_le_pow_left' h1 2
    rw [posNorm_sq, one_pow] at h
    exact le_add_self.trans h
  have hdecay : ∀ n : ℕ, avgNorm 2 z l (fun x => Ψ x - cellMean z l n Ψ x) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(s * n))) := by
    intro n
    have h := (ENNReal.le_tsum (f := fun i : ℕ => ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) *
      avgNorm 2 z l (fun x => Ψ x - cellMean z l i Ψ x) ^ 2) n).trans hfrac
    have e : ENNReal.ofReal ((3 : ℝ) ^ (2 * s * n)) =
        ENNReal.ofReal ((3 : ℝ) ^ (s * n)) ^ 2 := by
      rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast ((3 : ℝ) ^ (s * n)),
        ← Real.rpow_mul (by norm_num)]
      congr 2
      push_cast
      ring
    rw [e, ← mul_pow] at h
    have h' := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h.trans_eq (one_pow 2).symm)
    rw [Real.rpow_neg (by norm_num), ENNReal.ofReal_inv_of_pos (by positivity)]
    exact ENNReal.le_inv_iff_mul_le.2 ((mul_comm _ _).trans_le h')
  have hm : ∀ n, MemLp (cellMean z l n Ψ) 2 (volume.restrict (openSquare z l)) := fun n =>
    memLp_cellMean _ _ _ _ _ _
  have hmG : ∀ n, MemLp (cellMean z l n G) 2 (volume.restrict (openSquare z l)) := fun n =>
    memLp_cellMean _ _ _ _ _ _
  have hint : ∀ {v : Plane → E}, MemLp v 2 (volume.restrict (openSquare z l)) →
      Integrable (fun x => ⟪G x, v x⟫) (squareMeasure z l) := by
    intro v hv
    have hG' := (Norms.memLp_squareMeasure_iff hl).2 hG
    have hv' := (Norms.memLp_squareMeasure_iff hl).2 hv
    exact (hG'.norm.integrable_mul hv'.norm).mono'
      (hG'.aestronglyMeasurable.inner hv'.aestronglyMeasurable)
      (.of_forall fun _ => norm_inner_le_norm _ _)
  set I : ℕ → ℝ := fun n => ∫ x, ⟪G x, cellMean z l n Ψ x⟫ ∂squareMeasure z l with hI
  -- the first term
  have h0 : ENNReal.ofReal |I 0| ≤ w 0 := by
    have e : I 0 = ∫ x, ⟪cellMean z l 0 G x, cellMean z l 0 Ψ x⟫ ∂squareMeasure z l :=
      integral_inner_step hl hG (isStep_cellMean hl 0 Ψ)
    rw [e]
    refine (abs_integral_inner_le hl (hmG 0) (hm 0)).trans ?_
    simp only [hw, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul]
    exact mul_le_of_le_one_right' ((avgNorm_cellMean_le hl 0 hΨ).trans havg)
  -- the differences
  have hstep : ∀ n, ENNReal.ofReal |I (n + 1) - I n| ≤ c * w (n + 1) := by
    intro n
    have hD : IsStep z l (n + 1) (fun x => cellMean z l (n + 1) Ψ x - cellMean z l n Ψ x) :=
      (isStep_cellMean hl (n + 1) Ψ).sub ((isStep_cellMean hl n Ψ).mono hl (Nat.le_succ n))
    have e : I (n + 1) - I n = ∫ x, ⟪cellMean z l (n + 1) G x,
        cellMean z l (n + 1) Ψ x - cellMean z l n Ψ x⟫ ∂squareMeasure z l := by
      rw [← integral_inner_step hl hG hD]
      simp only [hI, inner_sub_right]
      rw [integral_sub (hint (hm _)) (hint (hm _))]
    rw [e]
    refine (abs_integral_inner_le hl (hmG _) (hD.memLp hl)).trans ?_
    refine (mul_le_mul' le_rfl ((avgNorm_cellMean_sub_le hl (Nat.le_succ n) hΨ).trans
      (hdecay n))).trans_eq ?_
    have e3 : (3 : ℝ) ^ (-(s * n)) = (3 : ℝ) ^ s * (3 : ℝ) ^ (-(s * (n + 1 : ℕ))) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    rw [e3, ENNReal.ofReal_mul (by positivity), hw, hc]
    ring
  have hN : ∀ N, ENNReal.ofReal (I N) ≤ c * ∑' i, w i := by
    intro N
    have h2 : ENNReal.ofReal (I N) ≤ c * ∑ i ∈ Finset.range (N + 1), w i := by
      induction N with
      | zero =>
          rw [Finset.sum_range_one]
          exact ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans h0).trans
            (le_mul_of_one_le_left' hc1)
      | succ N ih =>
          rw [Finset.sum_range_succ, mul_add]
          have e : I (N + 1) = I N + (I (N + 1) - I N) := by ring
          rw [e]
          refine ENNReal.ofReal_add_le.trans (add_le_add ih ?_)
          exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (hstep N)
    exact h2.trans (mul_le_mul' le_rfl (ENNReal.sum_le_tsum _))
  have hlim : Tendsto I atTop (𝓝 (∫ x, ⟪G x, Ψ x⟫ ∂squareMeasure z l)) := by
    have hb : ∀ n, ENNReal.ofReal |(∫ x, ⟪G x, Ψ x⟫ ∂squareMeasure z l) - I n| ≤
        avgNorm 2 z l G * avgNorm 2 z l (fun x => Ψ x - cellMean z l n Ψ x) := by
      intro n
      have hd : MemLp (fun x => Ψ x - cellMean z l n Ψ x) 2
          (volume.restrict (openSquare z l)) := hΨ.sub (hm n)
      have e : (∫ x, ⟪G x, Ψ x⟫ ∂squareMeasure z l) - I n =
          ∫ x, ⟪G x, Ψ x - cellMean z l n Ψ x⟫ ∂squareMeasure z l := by
        simp only [hI, inner_sub_right]
        rw [integral_sub (hint hΨ) (hint (hm _))]
      rw [e]
      exact abs_integral_inner_le hl hG hd
    have h3 : Tendsto (fun n => ENNReal.ofReal
        |(∫ x, ⟪G x, Ψ x⟫ ∂squareMeasure z l) - I n|) atTop (𝓝 0) := by
      have h4 := ENNReal.Tendsto.const_mul (a := avgNorm 2 z l G)
        (tendsto_avgNorm_sub_cellMean hl hΨ) (Or.inr (avgNorm_ne_top hl hG))
      rw [mul_zero] at h4
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
        (fun _ => zero_le) hb
    have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_zero] at h5
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs, abs_sub_comm] using h5
  exact le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hlim) hN

theorem TK.PosOfDecay.proof : TK.PosOfDecay.Stmt := by
  intro s t hs hst _
  set q : ℝ := (3 : ℝ) ^ (-(2 * (t - s))) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set A : ℝ≥0∞ := ∑' i : ℕ, ENNReal.ofReal (q ^ i) with hA
  have hAtop : A ≠ ∞ := (summable_geometric_of_lt_one hq0 hq1).tsum_ofReal_ne_top
  set a : ℝ := A.toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hAa : A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hAtop).symm
  set C : ℝ := 4 * a + 4 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun E _ _ _ z l hl Ψ => ?_⟩
  have decay : ∀ B : ℝ, (∀ i : ℕ, avgNorm 2 z l (fun x => Ψ x - cellMean z l i Ψ x) ≤
      ENNReal.ofReal (B * 3 ^ (-(t * i)))) → fracSq s z l Ψ ≤ ENNReal.ofReal B ^ 2 * A := by
    intro B hB
    rw [fracSq, hA, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    refine (mul_le_mul' le_rfl (pow_le_pow_left' (hB i) 2)).trans_eq ?_
    have e : (3 : ℝ) ^ (2 * s * i) * ((3 : ℝ) ^ (-(t * i))) ^ 2 = q ^ i := by
      rw [hq, ← Real.rpow_natCast ((3 : ℝ) ^ (-(t * i))), ← Real.rpow_natCast
        ((3 : ℝ) ^ (-(2 * (t - s)))), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    rw [ENNReal.ofReal_mul' (by positivity), mul_pow, ← e, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (p := (3 : ℝ) ^ (-(t * i))) (by positivity)]
    ring
  refine ⟨fun B hB => ?_, ?_⟩
  · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [fracSemi_sq, ENNReal.ofReal_mul hC0.le, mul_pow, mul_comm (_ ^ 2)]
    refine (decay B hB).trans (mul_le_mul' le_rfl ?_)
    rw [hAa, ← ENNReal.ofReal_pow hC0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hC]
    nlinarith
  rcases eq_or_ne (holderNorm t z l Ψ) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (by simpa using hC0)]
    exact le_top
  set K : ℝ := (holderNorm t z l Ψ).toReal with hK
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hKe : holderNorm t z l Ψ = ENNReal.ofReal K := (ENNReal.ofReal_toReal htop).symm
  obtain ⟨hsup, hhol⟩ := Norms.holderNorm_bounds hl hK0 hKe.le
  have ht0 : 0 < t := hs.trans hst
  have hcont : ContinuousOn Ψ (openSquare z l) := by
    intro x hx
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun y => K * (‖y - x‖ / l) ^ t) (𝓝[openSquare z l] x) (𝓝 0) := by
      have h2 : Continuous fun y : Plane => K * (‖y - x‖ / l) ^ t :=
        continuous_const.mul ((((continuous_id.sub continuous_const).norm).div_const l).rpow_const
          fun _ => Or.inr ht0.le)
      have h3 := h2.tendsto x
      rw [sub_self, norm_zero, zero_div, Real.zero_rpow ht0.ne', mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hhol y hy x hx
  have hΨm : AEStronglyMeasurable Ψ (volume.restrict (openSquare z l)) :=
    hcont.aestronglyMeasurable (measurableSet_openSquare z l)
  have hprob := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have hae : ∀ᵐ x ∂squareMeasure z l, ‖Ψ x‖ ≤ K :=
    Measure.ae_smul_measure
      ((ae_restrict_mem (measurableSet_openSquare z l)).mono fun x hx => hsup x hx) _
  have havg : avgNorm 2 z l Ψ ≤ ENNReal.ofReal K := by
    refine (eLpNorm_le_of_ae_bound (aesm_squareMeasure hΨm) hae).trans ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul]
  have hΨ2 : MemLp Ψ 2 (volume.restrict (openSquare z l)) :=
    memLp_of_avgNorm_ne_top hl (ne_top_of_le_ne_top ENNReal.ofReal_ne_top havg)
  have hosc : ∀ i : ℕ, avgNorm 2 z l (fun x => Ψ x - cellMean z l i Ψ x) ≤
      ENNReal.ofReal (2 * K * 3 ^ (-(t * i))) := by
    intro i
    have h2 : ∀ᵐ x ∂squareMeasure z l,
        ‖Ψ x - cellMean z l i Ψ x‖ ≤ 2 * K * 3 ^ (-(t * i)) := by
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_mem_iUnion_cells (z := z) hl i] with x hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      have hs' := side_pos hl i
      have := Norms.isProbabilityMeasure_squareMeasure (z := subCentre z l (3 ^ i) k) hs'
      have hgk : Integrable Ψ (squareMeasure (subCentre z l (3 ^ i) k) (l / 3 ^ i)) :=
        ((Norms.memLp_squareMeasure_iff hs').2 (hΨ2.mono_measure
          (Measure.restrict_mono (cell_subset hl k) le_rfl))).integrable (by norm_num)
      have e : Ψ x - cellMean z l i Ψ x =
          ∫ y, (Ψ x - Ψ y) ∂squareMeasure (subCentre z l (3 ^ i) k) (l / 3 ^ i) := by
        rw [integral_sub (integrable_const _) hgk, integral_const, probReal_univ, one_smul,
          cellMean_of_mem hl Ψ hk, cell, Norms.setAverage_eq_integral]
      rw [e]
      refine (norm_integral_le_of_norm_le_const (C := 2 * K * 3 ^ (-(t * i))) ?_).trans
        (by rw [probReal_univ, mul_one])
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_mem (measurableSet_openSquare _ _)] with y hy
      refine (hhol x (cell_subset hl k hk) y (cell_subset hl k hy)).trans ?_
      have h3 : ‖x - y‖ / l ≤ 2 * ((3 : ℝ) ^ i)⁻¹ := by
        rw [div_le_iff₀ hl]
        refine (norm_sub_le_of_mem_openSquare hk hy).trans_eq ?_
        ring
      have h4 : (2 * ((3 : ℝ) ^ i)⁻¹) ^ t ≤ 2 * 3 ^ (-(t * i)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by norm_num)
        · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ‹t ≤ 1›).trans_eq
            (Real.rpow_one 2)
        · rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
          congr 1
          ring
      refine (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow (by positivity) h3 ht0.le).trans h4) hK0).trans_eq ?_
      ring
    have hm : AEStronglyMeasurable (fun x => Ψ x - cellMean z l i Ψ x) (squareMeasure z l) :=
      aesm_squareMeasure (hΨm.sub (stronglyMeasurable_cellMean _ _ _ _).aestronglyMeasurable)
    refine (eLpNorm_le_of_ae_bound hm h2).trans ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul]
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, posNorm_sq, hKe]
  refine (add_le_add (pow_le_pow_left' havg 2) (decay _ hosc)).trans ?_
  have e : ENNReal.ofReal K ^ 2 + ENNReal.ofReal (2 * K) ^ 2 * A =
      ENNReal.ofReal (1 + 4 * a) * ENNReal.ofReal K ^ 2 := by
    rw [hAa, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_add zero_le_one
      (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    ring
  rw [e, ← ENNReal.ofReal_pow hC0.le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [hC]
  nlinarith

end PlanarDrift
