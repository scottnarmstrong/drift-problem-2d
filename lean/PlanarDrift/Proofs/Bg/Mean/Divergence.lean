module

public import PlanarDrift.Proofs.Bg.Mean.Square
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Target `Bg.MeanDivergence.Stmt` of node `b.stationary.mean`, §12.4: if a periodic
function is the divergence of a periodic field, then its mean over a cell is zero. The test
functions are the dilates `b (x / R)` of one bump function, and `R → ∞`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace NNReal

namespace PlanarDrift

theorem Bg.MeanDivergence.proof : Bg.MeanDivergence.Stmt := by
  intro F g hF hg hFper hgper hweak
  set M := ∫ x in unitCell, g x with hM
  -- the bump function
  let b : ContDiffBump (0 : Plane) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, LipschitzWith L (b : Plane → ℝ) :=
    ContDiff.lipschitzWith_of_hasCompactSupport b.hasCompactSupport
      (b.contDiff (n := 1)) one_ne_zero
  set I := ∫ x, b x with hI
  have hIpos : 0 < I := b.integral_pos
  have hFn : LocallyIntegrable (fun x => ‖F x‖) volume := BgMean.locallyIntegrable_norm hF
  have hFnper : ∀ k : Fin 2 → ℤ, ∀ᵐ x, ‖F (x + latticePoint k)‖ = ‖F x‖ :=
    fun k => (hFper k).mono fun x hx => by rw [hx]
  set A := ∫ x in unitCell, ‖F x‖ with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => norm_nonneg _
  set D := ∫ x in unitCell, |g x - M| with hD
  have hD0 : 0 ≤ D := integral_nonneg fun x => abs_nonneg _
  set K := 25 * L * A + 50 * L * D with hK
  have key : ∀ R : ℝ, 1 ≤ R → |M| * I * R ≤ K := by
    intro R hR
    have hR0 : 0 < R := by linarith
    set ψ : Plane → ℝ := fun x => b (R⁻¹ • x) with hψ
    have hψsm : ContDiff ℝ (⊤ : ℕ∞) ψ := b.contDiff.comp (contDiff_const_smul R⁻¹)
    have hψcs : HasCompactSupport ψ := b.hasCompactSupport.comp_smul (inv_ne_zero hR0.ne')
    have htest : IsTest univ ψ := ⟨hψsm, hψcs, subset_univ _⟩
    have hψlip : ∀ x y, |ψ x - ψ y| ≤ L / R * ‖x - y‖ := by
      intro x y
      have h := hL.dist_le_mul (R⁻¹ • x) (R⁻¹ • y)
      rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hR0)] at h
      calc |ψ x - ψ y| ≤ L * (R⁻¹ * ‖x - y‖) := h
        _ = L / R * ‖x - y‖ := by ring
    have hψ0 : ∀ x : Plane, R < ‖x‖ → ψ x = 0 := by
      intro x hx
      refine b.zero_of_le_dist ?_
      change (1 : ℝ) ≤ dist (R⁻¹ • x) 0
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR0),
        inv_mul_eq_div, one_le_div hR0]
      exact hx.le
    have hts : tsupport ψ ⊆ Metric.closedBall 0 R := by
      refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
      rw [mem_closedBall_zero_iff]
      exact not_lt.1 fun h => hx (hψ0 x h)
    set Q := openSquare (0 : Plane) (3 * R) with hQ
    have hball : Metric.closedBall 0 R ⊆ Q := by
      intro x hx i
      rw [mem_closedBall_zero_iff] at hx
      have h := (PiLp.norm_apply_le x i).trans hx
      rw [Real.norm_eq_abs] at h
      rw [PiLp.zero_apply, sub_zero]
      linarith
    -- the side of the flux
    have hgrad : ∀ x, ‖∇ ψ x‖ ≤ L / R := by
      intro x
      rw [gradient, LinearIsometryEquiv.norm_map]
      refine norm_fderiv_le_of_lip' ℝ (by positivity) (Filter.Eventually.of_forall fun y => ?_)
      exact hψlip y x
    have hgrad0 : ∀ x ∉ Q, ∇ ψ x = 0 := by
      intro x hx
      rw [gradient, fderiv_of_notMem_tsupport ℝ fun h => hx (hball (hts h)), map_zero]
    have hflux : |∫ x, ⟪F x, ∇ ψ x⟫| ≤ 25 * L * A * R := by
      have h1 : ∫ x, ⟪F x, ∇ ψ x⟫ = ∫ x in Q, ⟪F x, ∇ ψ x⟫ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hgrad0 x hx, inner_zero_right]).symm
      have hQint : IntegrableOn (fun x => ‖F x‖) Q :=
        (BgMean.integrableOn_biUnion_cellAt hFn _).mono_set
          (BgMean.openSquare_subset_biUnion_outerCells _ _)
      have h2 : ‖∫ x in Q, ⟪F x, ∇ ψ x⟫‖ ≤ ∫ x in Q, L / R * ‖F x‖ := by
        refine norm_integral_le_of_norm_le (hQint.const_mul _) (ae_of_all _ fun x => ?_)
        calc ‖⟪F x, ∇ ψ x⟫‖ ≤ ‖F x‖ * ‖∇ ψ x‖ := norm_inner_le_norm _ _
          _ ≤ ‖F x‖ * (L / R) := mul_le_mul_of_nonneg_left (hgrad x) (norm_nonneg _)
          _ = L / R * ‖F x‖ := mul_comm _ _
      have h3 : ∫ x in Q, ‖F x‖ ≤ (3 * R + 2) ^ 2 * A := by
        simpa only [abs_norm] using
          BgMean.setIntegral_openSquare_norm_le hFn hFnper 0 (r := 3 * R) (by linarith)
      have h4 : (3 * R + 2) ^ 2 * A ≤ 25 * R ^ 2 * A := by
        refine mul_le_mul_of_nonneg_right ?_ hA0
        nlinarith
      rw [h1, ← Real.norm_eq_abs]
      refine h2.trans ?_
      rw [integral_const_mul]
      calc L / R * ∫ x in Q, ‖F x‖ ≤ L / R * (25 * R ^ 2 * A) :=
            mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
        _ = 25 * L * A * R := by
            field_simp
    -- the side of the divergence
    set S := BgMean.outerCells (0 : Plane) (3 * R) with hS
    have hcells : ∀ f : Plane → ℝ, (∀ x ∉ Q, f x = 0) → LocallyIntegrable f volume →
        ∫ x, f x = ∑ k ∈ S, ∫ y in unitCell, f (y + latticePoint k) := by
      intro f hf0 hf
      have h1 : ∫ x in ⋃ k ∈ S, BgMean.cellAt k, f x = ∫ x, f x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
          hf0 x fun h => hx (BgMean.openSquare_subset_biUnion_outerCells _ _ h)
      rw [← h1, integral_biUnion_finset S (fun k _ => BgMean.measurableSet_cellAt k)
        (BgMean.pairwise_disjoint_cellAt.set_pairwise _) fun k _ =>
          BgMean.integrableOn_cellAt hf k]
      exact Finset.sum_congr rfl fun k _ => BgMean.setIntegral_cellAt_eq f k
    have hψQ : ∀ x ∉ Q, ψ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hball (hts h))
    have hgψ : LocallyIntegrable (fun x => g x * ψ x) volume := by
      simpa only [mul_comm, smul_eq_mul] using
        (hg.integrable_smul_left_of_hasCompactSupport hψsm.continuous hψcs).locallyIntegrable
    have hψint : LocallyIntegrable ψ volume := hψsm.continuous.locallyIntegrable
    have hdiff : (∫ x, g x * ψ x) - M * ∫ x, ψ x
        = ∑ k ∈ S, ∫ y in unitCell, (g y - M) * (ψ (y + latticePoint k) - ψ (latticePoint k)) := by
      rw [hcells _ (fun x hx => by rw [hψQ x hx, mul_zero]) hgψ, hcells ψ hψQ hψint,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsh : Continuous fun y : Plane => ψ (y + latticePoint k) :=
        hψsm.continuous.comp (continuous_id.add continuous_const)
      have hcs : HasCompactSupport fun y : Plane => ψ (y + latticePoint k) :=
        hψcs.comp_homeomorph (Homeomorph.addRight (latticePoint k))
      have hgi : IntegrableOn g unitCell := BgMean.integrableOn_unitCell hg
      have hgs : IntegrableOn (fun y => g y * ψ (y + latticePoint k)) unitCell := by
        have := hg.integrable_smul_left_of_hasCompactSupport hsh hcs
        simpa only [smul_eq_mul, mul_comm] using this.integrableOn
      have hsi : IntegrableOn (fun y => ψ (y + latticePoint k)) unitCell :=
        (hsh.integrable_of_hasCompactSupport hcs).integrableOn
      have hci : IntegrableOn (fun _ : Plane => M) unitCell :=
        BgMean.integrableOn_unitCell (locallyIntegrable_const M)
      have hgM : IntegrableOn (fun y => g y - M) unitCell := hgi.sub hci
      have hzero : ∫ y in unitCell, (g y - M) = 0 := by
        rw [integral_sub hgi hci, setIntegral_const, BgMean.volume_real_unitCell, one_smul,
          ← hM, sub_self]
      have hper : ∫ y in unitCell, g (y + latticePoint k) * ψ (y + latticePoint k)
          = ∫ y in unitCell, g y * ψ (y + latticePoint k) :=
        setIntegral_congr_ae BgMean.measurableSet_unitCell
          ((hgper k).mono fun y hy _ => by rw [hy])
      have h1 : IntegrableOn (fun y => (g y - M) * ψ (y + latticePoint k)) unitCell := by
        simp only [sub_mul]
        exact hgs.sub (hsi.const_mul M)
      have h2 : ∫ y in unitCell, (g y - M) * (ψ (y + latticePoint k) - ψ (latticePoint k))
          = ∫ y in unitCell, (g y - M) * ψ (y + latticePoint k) := by
        simp only [mul_sub (g _ - M)]
        rw [integral_sub h1 (hgM.mul_const _), integral_mul_const, hzero, zero_mul, sub_zero]
      rw [hper, h2]
      simp only [sub_mul]
      rw [integral_sub hgs (hsi.const_mul M), integral_const_mul]
    have herr : |(∫ x, g x * ψ x) - M * ∫ x, ψ x| ≤ 50 * L * D * R := by
      rw [hdiff]
      have hterm : ∀ k ∈ S,
          |∫ y in unitCell, (g y - M) * (ψ (y + latticePoint k) - ψ (latticePoint k))|
            ≤ 2 * L / R * D := by
        intro k _
        have hgM : IntegrableOn (fun y => g y - M) unitCell :=
          (BgMean.integrableOn_unitCell hg).sub
            (BgMean.integrableOn_unitCell (locallyIntegrable_const M))
        have hbd : ∀ᵐ y ∂volume.restrict unitCell,
            ‖(g y - M) * (ψ (y + latticePoint k) - ψ (latticePoint k))‖
              ≤ 2 * L / R * |g y - M| := by
          refine (ae_restrict_mem BgMean.measurableSet_unitCell).mono fun y hy => ?_
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          refine (hψlip _ _).trans ?_
          rw [add_sub_cancel_right]
          calc L / R * ‖y‖ ≤ L / R * 2 :=
                mul_le_mul_of_nonneg_left (BgMean.norm_le_of_mem_unitCell hy) (by positivity)
            _ = 2 * L / R := by ring
        rw [← Real.norm_eq_abs, hD, ← integral_const_mul]
        exact norm_integral_le_of_norm_le (hgM.abs.const_mul _) hbd
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (S.card : ℝ) ≤ 25 * R ^ 2 := by
        refine (BgMean.card_cells (0 : Plane) (r := 3 * R) (by linarith)).2.2.2.trans ?_
        nlinarith
      calc (S.card : ℝ) * (2 * L / R * D) ≤ 25 * R ^ 2 * (2 * L / R * D) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 50 * L * D * R := by
            field_simp
            ring
    have hψI : ∫ x, ψ x = R ^ 2 * I := by
      have h := Measure.integral_comp_inv_smul (volume : Measure Plane) (b : Plane → ℝ) R
      rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hR0 2), smul_eq_mul] at h
      exact h
    have hgb : |∫ x, g x * ψ x| ≤ 25 * L * A * R := by
      rwa [← abs_neg, ← hweak ψ htest]
    have hfin : |M| * (R ^ 2 * I) ≤ K * R := by
      have h1 : |M * ∫ x, ψ x| ≤ |∫ x, g x * ψ x| + |(∫ x, g x * ψ x) - M * ∫ x, ψ x| := by
        have := abs_sub (∫ x, g x * ψ x) ((∫ x, g x * ψ x) - M * ∫ x, ψ x)
        rwa [sub_sub_cancel] at this
      rw [abs_mul, hψI, abs_of_pos (mul_pos (pow_pos hR0 2) hIpos)] at h1
      rw [hψI] at herr
      calc |M| * (R ^ 2 * I) ≤ 25 * L * A * R + 50 * L * D * R := h1.trans (add_le_add hgb herr)
        _ = K * R := by
            rw [hK]
            ring
    refine le_of_mul_le_mul_right ?_ hR0
    calc |M| * I * R * R = |M| * (R ^ 2 * I) := by ring
      _ ≤ K * R := hfin
  by_contra h0
  have hpos : 0 < |M| * I := mul_pos (abs_pos.2 h0) hIpos
  have h := key (max 1 ((K + 1) / (|M| * I))) (le_max_left _ _)
  have h2 : K + 1 ≤ |M| * I * max 1 ((K + 1) / (|M| * I)) := by
    have := mul_le_mul_of_nonneg_left (le_max_right 1 ((K + 1) / (|M| * I))) hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  linarith

end PlanarDrift
