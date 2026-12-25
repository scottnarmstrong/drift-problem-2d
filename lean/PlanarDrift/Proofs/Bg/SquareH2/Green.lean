module

public import PlanarDrift.Statements.Bg.Harmonic
import PlanarDrift.Proofs.Bg.SquareH2.Tools
import PlanarDrift.Proofs.Bg.SquareH2.Positive
import PlanarDrift.Proofs.Bg.SquareH2.Chain
import PlanarDrift.Proofs.Bg.Spaces.Product
import PlanarDrift.Proofs.Bg.Spaces.Skew

/-! The target `Bg.GreenSquare` (`b.green.square`, §8.4): the lower bound for the Green function of
a square, without duality. The solution `y` is a nonnegative supersolution, and the functional at
`χ` is at most its value at a fixed cut-off function `θ`, which is `-∫ y Δθ`; the weak Harnack
inequality bounds this integral by the values of `y`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift

open Spaces

namespace SquareH2

private theorem exists_green_unit : ∃ c : ℝ, 0 < c ∧ ∀ (y : Plane → ℝ) (r : Plane → Plane),
    IsH10 (openSquare 0 1) y r →
    (∀ φ, IsTest (openSquare 0 1) φ → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in openSquare 0 1, ⟪r x, ∇ φ x⟫) →
    ∀ χ, IsTest (openSquare 0 (3 / 4)) χ → (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      ∀ᵐ x ∂volume.restrict (openSquare 0 (3 / 4)),
        c * ∫ x' in openSquare 0 1, ⟪r x', ∇ χ x'⟫ ≤ y x := by
  obtain ⟨c, hc, hH⟩ := exists_weak_harnack
  have hs1 : openSquare (0 : Plane) (3 / 4) ⊆ openSquare 0 (7 / 8) := fun x hx i =>
    (hx i).trans (by norm_num)
  have hs2 : openSquare (0 : Plane) (7 / 8) ⊆ openSquare 0 1 := fun x hx i =>
    (hx i).trans (by norm_num)
  have hcl : closure (openSquare (0 : Plane) (3 / 4)) ⊆ openSquare 0 (7 / 8) := by
    have hcl' : IsClosed {x : Plane | ∀ i, |x i - (0 : Plane) i| ≤ 3 / 4 / 2} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    have hle : openSquare (0 : Plane) (3 / 4) ⊆ {x | ∀ i, |x i - (0 : Plane) i| ≤ 3 / 4 / 2} :=
      fun x hx i => (hx i).le
    exact fun x hx i => lt_of_le_of_lt (closure_minimal hle hcl' hx i) (by norm_num)
  obtain ⟨η, hη, hη1⟩ := exists_isTest_one_nhds
    (isBounded_openSquare 0 (3 / 4)).isCompact_closure (isOpen_openSquare 0 (7 / 8)) hcl
  -- the cut-off function is not negative
  have hθ : IsTest (openSquare 0 (7 / 8)) fun x => η x * η x := hη.smooth_mul hη.contDiff
  have hθ1 : ∀ x ∈ openSquare (0 : Plane) (3 / 4), η x * η x = 1 := fun x hx => by
    rw [(hη1 x (subset_closure hx)).eq_of_nhds, one_mul]
  set D : Plane → ℝ := fun x => ∑ i : Fin 2,
    fderiv ℝ (fun w => fderiv ℝ (fun x => η x * η x) w (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) with hD
  have hDt : ∀ i : Fin 2, IsTest (openSquare 0 (7 / 8)) fun x =>
      fderiv ℝ (fun w => fderiv ℝ (fun x => η x * η x) w (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) := fun i => (hθ.fderiv_apply _).fderiv_apply _
  have hDt' : IsTest (openSquare 0 (7 / 8)) D := by
    have h := (hDt 0).add (hDt 1)
    refine (congrArg (IsTest (openSquare 0 (7 / 8))) ?_).mp h
    funext x
    simp only [hD, Fin.sum_univ_two, Pi.add_apply]
  obtain ⟨M, hM⟩ := hDt'.continuous.bounded_above_of_compact_support hDt'.compact
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨c / (M + 1), by positivity, fun y r hy h χ hχ hχ1 => ?_⟩
  have hy0 := nonneg_of_supersolution hy h
  have hθ' := hθ.mono hs2
  have hχ' := (hχ.mono hs1).mono hs2
  -- comparison with the cut-off function
  have h1 : ∫ x in openSquare 0 1, ⟪r x, ∇ χ x⟫ ≤
      ∫ x in openSquare 0 1, ⟪r x, ∇ (fun x => η x * η x) x⟫ := by
    have ht : IsTest (openSquare 0 1) fun x => η x * η x + -1 * χ x := hθ'.add (hχ'.const_mul _)
    have h2 := h _ ht fun x => by
      by_cases hx : x ∈ openSquare (0 : Plane) (3 / 4)
      · rw [hθ1 x hx]
        linarith [(hχ1 x).2]
      · rw [hχ.eq_zero_of_notMem hx, mul_zero, add_zero]
        exact mul_self_nonneg _
    have hg : ∀ x, ∇ (fun x => η x * η x + -1 * χ x) x =
        ∇ (fun x => η x * η x) x - ∇ χ x := fun x => by
      ext i
      rw [gradient_apply, PiLp.sub_apply, gradient_apply, gradient_apply,
        fderiv_fun_add (hθ'.differentiable x) ((hχ'.const_mul (-1)).differentiable x),
        fderiv_const_mul (hχ'.differentiable x)]
      simp [sub_eq_add_neg]
    simp only [hg, inner_sub_right] at h2
    rw [integral_sub (integrable_inner_of_memLp hy.gradMemLp (hθ'.memLp_gradient 2 _))
      (integrable_inner_of_memLp hy.gradMemLp (hχ'.memLp_gradient 2 _))] at h2
    linarith
  have hfin := isFiniteMeasure_openSquare 0 1
  have hyi : Integrable y (volume.restrict (openSquare 0 1)) := hy.memLp.integrable one_le_two
  have hI0 : 0 ≤ ∫ x in openSquare 0 (7 / 8), y x :=
    integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hs2 hy0)
  have h3 : ∫ x in openSquare 0 1, ⟪r x, ∇ (fun x => η x * η x) x⟫ ≤
      M * ∫ x in openSquare 0 (7 / 8), y x := by
    rw [integral_inner_gradient hy.toIsH1 hθ', ← integral_neg]
    have e : ∫ x in openSquare 0 (7 / 8), y x =
        ∫ x in openSquare 0 1, (openSquare 0 (7 / 8)).indicator y x := by
      rw [setIntegral_indicator (isOpen_openSquare 0 _).measurableSet,
        inter_eq_self_of_subset_right hs2]
    rw [e, ← integral_const_mul]
    refine integral_mono_ae (hy.memLp.integrable_mul (hDt'.memLp 2 _)).neg
      ((hyi.indicator (isOpen_openSquare 0 _).measurableSet).const_mul _) ?_
    filter_upwards [hy0] with x hx
    change -(y x * D x) ≤ _
    by_cases hxP : x ∈ openSquare 0 (7 / 8)
    · rw [indicator_of_mem hxP]
      have h4 := (abs_le.1 (hM x)).1
      nlinarith
    · rw [indicator_of_notMem hxP, hDt'.eq_zero_of_notMem hxP]
      simp
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs1 (hH y r hy.toIsH1 h hy0)] with x hx
  refine le_trans ?_ hx
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  linarith

end SquareH2

/-- `b.green.square`. The Green function of a square is bounded from below in the concentric square
of `3/4` of its side. -/
theorem Bg.GreenSquare.proof : Bg.GreenSquare.Stmt := by
  obtain ⟨c, hc, H⟩ := SquareH2.exists_green_unit
  refine ⟨c, hc, fun z l hl G r y _ hy hpos heq χ hχ hχ1 => ?_⟩
  have hl0 := hl.ne'
  have hy' := hy.comp_affine z hl0
  have hs : openSquare z (3 / 4 * l) ⊆ openSquare z l := fun x hx i =>
    (hx i).trans_le (by linarith)
  have hsc : (fun y : Plane => z + l • y) ⁻¹' openSquare z (3 / 4 * l) = openSquare 0 (3 / 4) := by
    ext x
    refine forall_congr' fun i => ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, PiLp.zero_apply,
      sub_zero, abs_mul, abs_of_pos hl]
    rw [show 3 / 4 * l / 2 = l * (3 / 4 / 2) by ring, mul_lt_mul_iff_right₀ hl]
  have hinner : ∀ φ : Plane → ℝ, Differentiable ℝ φ →
      ∫ x in openSquare 0 1, ⟪l • r (z + l • x), ∇ φ x⟫ =
        ∫ x in openSquare z l, ⟪r x, ∇ (fun x => φ (l⁻¹ • (-z + x))) x⟫ := fun φ hφ => by
    rw [← SquareH2.integral_inner_affine z hl0 r hφ, preimage_openSquare z hl]
  rw [preimage_openSquare z hl] at hy'
  have hχ' := isTest_comp_affine (z := z) hχ hl0
  rw [hsc] at hχ'
  have key := H _ _ hy' (fun φ hφ hφ0 => by
    rw [← preimage_openSquare z hl] at hφ
    have hψ := isTest_comp_inv_affine hφ hl0
    rw [hinner φ hφ.differentiable, heq _ hψ]
    exact hpos _ hψ fun x => hφ0 _) _ hχ' fun x => hχ1 _
  rw [hinner _ hχ'.differentiable] at key
  simp only [smul_inv_smul₀ hl0, add_neg_cancel_left] at key
  rw [heq χ (hχ.mono hs), ← hsc] at key
  have hmap := map_affine_restrict z hl0 (openSquare z (3 / 4 * l))
  have h1 := (measurableEmbedding_affine z hl0).ae_map_iff
    (p := fun x => c * ∫ x' in openSquare z l, ⟪G x', ∇ χ x'⟫ ≤ y x)
    (μ := volume.restrict ((fun y : Plane => z + l • y) ⁻¹' openSquare z (3 / 4 * l)))
  have h2 := h1.2 key
  rw [hmap] at h2
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 (by positivity)).ne').1 h2

end PlanarDrift
