module

public import PlanarDrift.Proofs.Bg.Spaces.Rot
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! For the target `Bg.WeakPotential`, node `b.h1` (§6.2): the mollification of a field which is
weakly curl free in an open set is curl free at the points far from the boundary. -/

public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace Convolution

namespace PlanarDrift.Spaces

/-- The components of the derivative of a mollified field. -/
theorem fderiv_mollify_apply (ρ : ContDiffBump (0 : Plane)) {F : Plane → Plane}
    (hF : LocallyIntegrable F) (x v : Plane) (i : Fin 2) :
    (fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) x v) i =
      ∫ t, fderiv ℝ (ρ.normed volume) (x - t) v * F t i := by
  have hc : HasCompactSupport (ρ.normed (volume : Measure Plane)) := ρ.hasCompactSupport_normed
  have hd : ContDiff ℝ 1 (ρ.normed (volume : Measure Plane)) := ρ.contDiff_normed
  have hi := ((hc.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane)
    (hd.continuous_fderiv (by simp)) hF x).integrable_swap
  rw [(hc.hasFDerivAt_convolution_left _ hd hF x).fderiv, convolution_eq_swap]
  let T : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.apply ℝ Plane v)
  exact (T.integral_comp_comm hi).symm

/-- A mollification of a weakly curl free field is curl free. -/
theorem curl_mollify {U : Set Plane} (ρ : ContDiffBump (0 : Plane)) {F F₀ : Plane → Plane}
    (hF₀ : LocallyIntegrable F₀) (hFF : F₀ =ᵐ[volume.restrict U] F)
    (h : ∀ φ, IsTest U φ → ∫ x in U, ⟪F x, rot (∇ φ x)⟫ = 0) {x : Plane}
    (hx : Metric.closedBall x ρ.rOut ⊆ U) :
    (fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F₀) x
        (EuclideanSpace.single 0 1)) 1 =
      (fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F₀) x
        (EuclideanSpace.single 1 1)) 0 := by
  set η : Plane → ℝ := ρ.normed volume with hη
  have hc : HasCompactSupport η := ρ.hasCompactSupport_normed
  have hηd : Differentiable ℝ η := (ρ.contDiff_normed (n := 1)).differentiable (by simp)
  have hφ : IsTest U fun t => η (x - t) := by
    refine ⟨ρ.contDiff_normed.comp (contDiff_const.sub contDiff_id),
      hc.comp_homeomorph (Homeomorph.subLeft x), fun t ht => hx ?_⟩
    have h1 := tsupport_comp_subset_preimage η (Homeomorph.subLeft x).continuous ht
    rw [mem_preimage, ρ.tsupport_normed_eq] at h1
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    simpa using h1
  have hgr : ∀ t (i : Fin 2), ∇ (fun t => η (x - t)) t i =
      -fderiv ℝ η (x - t) (EuclideanSpace.single i 1) := fun t i => by
    rw [gradient_apply]
    have h2 := (hηd (x - t)).hasFDerivAt.comp t ((hasFDerivAt_id (𝕜 := ℝ) t).const_sub x)
    have h3 : fderiv ℝ (fun t => η (x - t)) t = _ := h2.fderiv
    rw [h3]
    simp
  have hint : ∀ v (i : Fin 2), Integrable fun t => fderiv ℝ η (x - t) v * F₀ t i := fun v i => by
    have hi := ((hc.fderiv ℝ).convolutionExists_left
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).precompL Plane)
      ((ρ.contDiff_normed (n := 1)).continuous_fderiv (by simp)) hF₀ x).integrable_swap
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ Plane v)).integrable_comp hi
  rw [fderiv_mollify_apply ρ hF₀, fderiv_mollify_apply ρ hF₀, ← sub_eq_zero,
    ← integral_sub (hint _ _) (hint _ _), ← neg_eq_zero, ← integral_neg, ← h _ hφ,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
  · refine integral_congr_ae ?_
    filter_upwards [hFF] with t ht
    rw [real_inner_comm, inner_rot, hgr, hgr, ht]
    ring
  · intro t ht
    have h0 : ∀ i : Fin 2, fderiv ℝ η (x - t) (EuclideanSpace.single i 1) = 0 := fun i => by
      rw [← neg_eq_zero, ← hgr, hφ.gradient_eq_zero_of_notMem ht]
      rfl
    rw [h0, h0]
    ring

end PlanarDrift.Spaces
