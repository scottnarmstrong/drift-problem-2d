module

public import PlanarDrift.Proofs.Flow.ComparisonB.Fn
public import PlanarDrift.Proofs.Elliptic.Norms.Product
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Changes
public import PlanarDrift.Proofs.Bg.Spaces.Cutoff
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! For `Flow.Difference.Stmt`, §7.7: the product of the function `ω` with a function in `H¹`
of the square `(-1,1)²` is a source, with the norm of `H^{9/10}` in this square. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient

namespace PlanarDrift.FlowClose

/-- A test function and its derivative are bounded. -/
theorem exists_test_bound {U : Set Plane} {χ : Plane → ℝ} (h : IsTest U χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |χ x| ≤ B ∧ ‖fderiv ℝ χ x‖ ≤ B := by
  obtain ⟨B₁, h1⟩ := h.compact.exists_bound_of_continuous h.contDiff.continuous
  obtain ⟨B₂, h2⟩ := h.hasCompactSupport_gradient.exists_bound_of_continuous h.continuous_gradient
  exact ⟨max B₁ B₂, ((norm_nonneg _).trans (h1 0)).trans (le_max_left _ _),
    fun x => ⟨(h1 x).trans (le_max_left _ _),
      (Basic.norm_gradient_eq χ x ▸ h2 x).trans (le_max_right _ _)⟩⟩

private theorem holderNorm_smul_id_le {χ : Plane → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hχ : ContDiff ℝ 1 χ)
    (hB : ∀ x, |χ x| ≤ B ∧ ‖fderiv ℝ χ x‖ ≤ B) :
    holderNorm 1 0 2 (fun x => χ x • ContinuousLinearMap.id ℝ Plane) ≤
      ENNReal.ofReal (3 * B) := by
  have h1 (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ Plane‖ ≤ |c| := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
  have h2 (x y : Plane) : |χ x - χ y| ≤ B * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hχ.differentiable (by simp) x) (fun x _ => (hB x).2) (mem_univ y) (mem_univ x)
  rw [show 3 * B = B + 2 * B by ring, ENNReal.ofReal_add hB0 (by positivity),
    ENNReal.ofReal_mul (by norm_num), holderNorm, Real.rpow_one]
  refine add_le_add (iSup₂_le fun x _ => ?_) (mul_le_mul_right (iSup₂_le fun x _ =>
    iSup₂_le fun y _ => ?_) _)
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((h1 _).trans (hB x).1)
  · rw [ENNReal.rpow_one]
    refine ENNReal.div_le_of_le_mul ?_
    have e : χ x • ContinuousLinearMap.id ℝ Plane - χ y • ContinuousLinearMap.id ℝ Plane =
        (χ x - χ y) • ContinuousLinearMap.id ℝ Plane := (sub_smul _ _ _).symm
    rw [e, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hB0]
    exact ENNReal.ofReal_le_ofReal ((h1 _).trans (h2 x y))

/-- Multiplication by a test function of `(-1,1)²`, from `H^{9/10}` of this square to the
sources. -/
theorem exists_mulSource : ∃ C : ℝ, 0 < C ∧ ∀ (χ : Plane → ℝ) (B : ℝ), IsTest (openSquare 0 2) χ →
    (∀ x, |χ x| ≤ B ∧ ‖fderiv ℝ χ x‖ ≤ B) → ∀ (f : Plane → ℝ) (p : Plane → Plane),
    IsH1 (openSquare 0 2) f p → ∃ u : SourceSpace, u.fn =ᵐ[volume] (fun x => χ x * f x) ∧
      ENNReal.ofReal ‖u‖ ≤ ENNReal.ofReal (C * B) * funNorm (1 / 10) 0 2 f p := by
  obtain ⟨C₀, hC₀, hP⟩ := TK.Product.proof (1 / 10) 1 (by norm_num) (by norm_num) (by norm_num)
    le_rfl
  obtain ⟨C₁, hC₁, hG⟩ := TK.GridChange.proof (1 / 10) 2 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨3 + 9 * C₁ * (1 + C₀), by positivity, fun χ B hχ hB f p h => ?_⟩
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  have hc1 : ContDiff ℝ 1 χ := hχ.contDiff.of_le (by exact_mod_cast le_top)
  have hU := LocalSpace.isOpen_square 0 2
  have hsub : openSquare (0 : Plane) 2 ⊆ openSquare 0 3 := fun x hx i => (hx i).trans (by norm_num)
  have hm := h.mul_cutoff hU hχ
  have hx3 := (hm.extend hU (LocalSpace.isOpen_square 0 3) hsub).toIsH1
  have e1 : (openSquare 0 2).indicator (fun x => χ x * f x) = fun x => χ x * f x := by
    refine indicator_eq_self.2 fun x hx => ?_
    by_contra h'
    exact hx (by simp [hχ.eq_zero_of_notMem h'])
  obtain ⟨u, hu, hun⟩ := exists_source hx3 fun x hx => indicator_of_notMem hx _
  refine ⟨u, hu.trans (.of_forall fun x => congrFun e1 x), ?_⟩
  rw [hun, ENNReal.ofReal_toReal (Norms.funNorm_ne_top (by norm_num) _ hx3)]
  have m1 : MemLp (fun x => χ x • p x) 2 (volume.restrict (openSquare 0 2)) := by
    refine h.gradMemLp.of_le_mul (c := B) (hc1.continuous.aestronglyMeasurable.smul
      h.gradMemLp.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hB x).1 (norm_nonneg _)
  have m2 : MemLp (fun x => f x • ∇ χ x) 2 (volume.restrict (openSquare 0 2)) := by
    refine h.memLp.of_le_mul (c := B) (h.memLp.aestronglyMeasurable.smul
      hχ.continuous_gradient.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_smul, mul_comm, Basic.norm_gradient_eq]
    exact mul_le_mul_of_nonneg_right (hB x).2 (norm_nonneg _)
  have hae {E : Type} [NormedAddCommGroup E] {g : Plane → E}
      (hg : MemLp g 2 (volume.restrict (openSquare 0 2))) :
      AEStronglyMeasurable g (squareMeasure 0 2) :=
    ((Norms.memLp_squareMeasure_iff h2).2 hg).aestronglyMeasurable
  have a1 : avgNorm 2 0 2 (fun x => χ x * f x) ≤ ENNReal.ofReal B * avgNorm 2 0 2 f := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hae hm.memLp) (.of_forall fun x => ?_) 2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB x).1 (norm_nonneg _)
  have a2 : avgNorm 2 0 2 (fun x => f x • ∇ χ x) ≤ ENNReal.ofReal B * avgNorm 2 0 2 f := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hae m2) (.of_forall fun x => ?_) 2
    rw [norm_smul, mul_comm, Basic.norm_gradient_eq]
    exact mul_le_mul_of_nonneg_right (hB x).2 (norm_nonneg _)
  have a3 := (hP Plane Plane 0 2 (3 * B) h2 _ (holderNorm_smul_id_le hB0 hc1 hB) p).2
  simp only [smul_apply, ContinuousLinearMap.id_apply] at a3
  have a4 : negNorm (1 / 10) 0 2 (fun x => χ x • p x + f x • ∇ χ x) ≤
      ENNReal.ofReal (C₀ * (3 * B)) * negNorm (1 / 10) 0 2 p +
        ENNReal.ofReal B * avgNorm 2 0 2 f :=
    (Norms.negNorm_add_le _ m1 m2).trans (add_le_add a3
      ((Norms.negNorm_le_avgNorm h2 _ m2).trans a2))
  have a5 := (hG Plane 0 0 2 3 h2 (by norm_num) (by norm_num) (by norm_num)
    (fun x => χ x • p x + f x • ∇ χ x)).2
  have a6 : avgNorm 2 0 3 ((openSquare 0 2).indicator fun x => χ x * f x) ≤
      avgNorm 2 0 2 fun x => χ x * f x := by
    have e : (squareMeasure 0 3).restrict (openSquare 0 2) ≤ squareMeasure 0 2 := by
      rw [Triadic.squareMeasure_eq_smul 0 (by norm_num : (0 : ℝ) < 3),
        Triadic.squareMeasure_eq_smul 0 h2, Measure.restrict_smul,
        Measure.restrict_restrict (NormsGrid.measurableSet_openSquare 0 2), inter_eq_left.2 hsub]
      refine Measure.le_iff'.2 fun s => ?_
      simp only [Measure.smul_apply, smul_eq_mul]
      gcongr
      norm_num
    rw [avgNorm, eLpNorm_indicator_eq_eLpNorm_restrict (NormsGrid.measurableSet_openSquare 0 2)]
    exact eLpNorm_mono_measure _ e
  have hF : ENNReal.ofReal B * avgNorm 2 0 2 f ≤ ENNReal.ofReal B * funNorm (1 / 10) 0 2 f p := by
    gcongr; exact le_self_add
  have hN : negNorm (1 / 10) 0 2 p ≤ funNorm (1 / 10) 0 2 f p := by
    refine le_trans ?_ le_add_self
    exact le_mul_of_one_le_left' (by simp)
  rw [funNorm]
  calc _ ≤ ENNReal.ofReal B * funNorm (1 / 10) 0 2 f p + ENNReal.ofReal 3 * (ENNReal.ofReal C₁ *
        (ENNReal.ofReal (C₀ * (3 * B)) * funNorm (1 / 10) 0 2 f p +
          ENNReal.ofReal B * funNorm (1 / 10) 0 2 f p)) := by
        refine add_le_add ((a6.trans a1).trans hF) ?_
        gcongr
        refine a5.trans ?_
        gcongr
        refine a4.trans ?_
        gcongr
    _ = ENNReal.ofReal (B + 3 * (C₁ * (C₀ * (3 * B) + B))) * funNorm (1 / 10) 0 2 f p := by
        rw [ENNReal.ofReal_add hB0 (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
          ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_add (by positivity) hB0]
        ring
    _ ≤ _ := by
        gcongr
        have : 0 ≤ C₁ * B := by positivity
        nlinarith

end PlanarDrift.FlowClose
