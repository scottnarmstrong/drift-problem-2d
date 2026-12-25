-- Adapted from an unpublished Lean project of S. Armstrong.
module

public import PlanarDrift.Proofs.Bg.SpacesNew.ContDiff
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import PlanarDrift.Proofs.Bg.Basic.Square

/-! For the target `Bg.WeakPotential`, node `b.h1` (§6.2): the potential of a curl free field of
class `C¹` in a convex open set of the plane, and in a square as a function in `H¹`. -/

public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.Spaces

/-- The potential of a curl free field in a convex open set. -/
theorem exists_potential {U : Set Plane} (hU : IsOpen U) (hc : Convex ℝ U) {F : Plane → Plane}
    (hF : ContDiffOn ℝ 1 F U)
    (hcurl : ∀ x ∈ U, (fderiv ℝ F x (EuclideanSpace.single 0 1)) 1 =
      (fderiv ℝ F x (EuclideanSpace.single 1 1)) 0) :
    ∃ v : Plane → ℝ, ∀ x ∈ U, HasGradientAt v (F x) x := by
  have hd : DifferentiableOn ℝ F U := hF.differentiableOn (by norm_num)
  have hT : ∀ x ∈ U, HasFDerivAt (fun y => innerSL ℝ (F y))
      ((innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).comp (fderiv ℝ F x)) x := fun x hx =>
    (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).hasFDerivAt.comp x
      ((hd x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  obtain ⟨v, hv⟩ : ∃ v : Plane → ℝ, ∀ x ∈ U, HasFDerivAt v (innerSL ℝ (F x)) x := by
    refine hc.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
      (fun x hx => (hT x hx).differentiableAt.differentiableWithinAt) ?_
    intro x hx a b
    rw [(hT x hx).fderiv]
    have key : ∀ c : Plane, fderiv ℝ F x c =
        c 0 • fderiv ℝ F x (EuclideanSpace.single 0 1) +
          c 1 • fderiv ℝ F x (EuclideanSpace.single 1 1) := by
      intro c
      conv_lhs => rw [show c = c 0 • EuclideanSpace.single 0 1 +
          c 1 • EuclideanSpace.single 1 1 by ext i; fin_cases i <;> simp]
      simp only [map_add, map_smul]
    have h := hcurl x hx
    change ⟪fderiv ℝ F x a, b⟫ = ⟪fderiv ℝ F x b, a⟫
    rw [key a, key b]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, h]
    ring
  refine ⟨v, fun x hx => ?_⟩
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hv x hx

/-- A field of class `C¹` in the plane which is curl free in a square is there the gradient of a
function in `H¹`. -/
theorem exists_isH1_of_curl_free (z : Plane) (l : ℝ) {G : Plane → Plane} (hG : ContDiff ℝ 1 G)
    (hcurl : ∀ x ∈ openSquare z l, (fderiv ℝ G x (EuclideanSpace.single 0 1)) 1 =
      (fderiv ℝ G x (EuclideanSpace.single 1 1)) 0) :
    ∃ v, IsH1 (openSquare z l) v G := by
  set Q := openSquare z l with hQ
  have hQo : IsOpen Q := isOpen_openSquare z l
  have hQb : Bornology.IsBounded Q := isBounded_openSquare z l
  have hfin : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_openSquare z l
  obtain ⟨v, hv⟩ := exists_potential hQo (Basic.convex_openSquare z l) hG.contDiffOn hcurl
  have hgr : ∀ x ∈ Q, ∇ v x = G x := fun x hx => (hv x hx).gradient
  have hvd : DifferentiableOn ℝ v Q := fun x hx =>
    (hv x hx).differentiableAt.differentiableWithinAt
  have hfd : ∀ x ∈ Q, fderiv ℝ v x = InnerProductSpace.toDual ℝ Plane (G x) := fun x hx =>
    (hasGradientAt_iff_hasFDerivAt.1 (hv x hx)).fderiv
  have hvc : ContDiffOn ℝ 1 v Q := by
    rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_fderiv_of_isOpen hQo]
    refine ⟨hvd, by simp, contDiffOn_zero.2 ?_⟩
    exact ((InnerProductSpace.toDual ℝ Plane).continuous.comp hG.continuous).continuousOn.congr hfd
  obtain ⟨M, hM⟩ := (hQb.isCompact_closure.image hG.continuous).isBounded.exists_norm_le
  have hM' : ∀ x ∈ Q, ‖G x‖ ≤ M := fun x hx => hM _ (mem_image_of_mem _ (subset_closure hx))
  have hGm : MemLp G 2 (volume.restrict Q) :=
    MemLp.of_bound hG.continuous.aestronglyMeasurable M
      ((ae_restrict_iff' hQo.measurableSet).2 (Filter.Eventually.of_forall hM'))
  have hgae : ∇ v =ᵐ[volume.restrict Q] G :=
    (ae_restrict_iff' hQo.measurableSet).2 (Filter.Eventually.of_forall hgr)
  obtain ⟨R, hR⟩ := hQb.exists_norm_le
  have hvm : MemLp v 2 (volume.restrict Q) := by
    rcases Q.eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · simp [h]
    refine MemLp.of_bound (hvd.continuousOn.aestronglyMeasurable hQo.measurableSet)
      (‖v x₀‖ + M * (R + ‖x₀‖)) ((ae_restrict_iff' hQo.measurableSet).2
        (Filter.Eventually.of_forall fun x hx => ?_))
    have h1 := (Basic.convex_openSquare z l).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := v)
      (C := M) (fun y hy => (hv y hy).differentiableAt)
      (fun y hy => by rw [hfd y hy, LinearIsometryEquiv.norm_map]; exact hM' y hy) hx₀ hx
    have h2 : ‖x - x₀‖ ≤ R + ‖x₀‖ := (norm_sub_le _ _).trans (by linarith [hR x hx])
    have h3 : 0 ≤ M := (norm_nonneg _).trans (hM' x hx)
    have h4 : ‖v x‖ ≤ ‖v x₀‖ + ‖v x - v x₀‖ := norm_le_norm_add_norm_sub' _ _
    linarith [mul_le_mul_of_nonneg_left h2 h3]
  exact ⟨v, (Bg.H1OfContDiff.proof Q hQo v hvc hvm (hGm.ae_eq hgae.symm)).congr_ae
    (Filter.EventuallyEq.refl _ _) hgae⟩

end PlanarDrift.Spaces
