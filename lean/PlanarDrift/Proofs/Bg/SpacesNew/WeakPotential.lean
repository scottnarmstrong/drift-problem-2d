module

public import PlanarDrift.Proofs.Bg.SpacesNew.Closed
public import PlanarDrift.Proofs.Bg.SpacesNew.Potential
public import PlanarDrift.Proofs.Bg.SpacesNew.Mollify
public import PlanarDrift.Proofs.Bg.SpacesNew.Shift

/-! Target `Bg.WeakPotential`, node `b.h1` ("Hence it is a gradient", §6.2). The field is extended
by zero, mollified, and read on a square which is a little smaller, brought back by a dilation:
this is
a smooth curl free field close to the given one in `L²`. The gradients are closed in `L²`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal Convolution

namespace PlanarDrift

namespace Spaces

/-- The mollification as an average for a probability measure. -/
theorem mollify_eq_integral (ρ : ContDiffBump (0 : Plane)) (F : Plane → Plane) (x : Plane) :
    (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) x =
      ∫ t, F (x - t) ∂(volume.withDensity fun t => ENNReal.ofReal (ρ.normed volume t)) := by
  have hm : Measurable fun t => ENNReal.ofReal (ρ.normed (volume : Measure Plane) t) :=
    ENNReal.measurable_ofReal.comp ρ.continuous_normed.measurable
  rw [integral_withDensity_eq_integral_toReal_smul hm (by simp), convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [ENNReal.toReal_ofReal (ρ.nonneg_normed (μ := (volume : Measure Plane)) t)]

/-- A mollification of a field on a slightly smaller square, brought back by a dilation, is close to
the field in `L²`. -/
theorem eLpNorm_mollify_sub_le {F : Plane → Plane} (hFs : StronglyMeasurable F)
    (hF : MemLp F 2 volume) {S : Set Plane} {z : Plane} {s δ : ℝ} {ε : ℝ≥0∞}
    (h : ∀ t : Plane, ‖t‖ < δ →
      eLpNorm (fun x => F (z + s • (x - z) - t) - F x) 2 (volume.restrict S) ≤ ε)
    (ρ : ContDiffBump (0 : Plane)) (hρ : ρ.rOut ≤ δ) :
    eLpNorm (fun x => (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F)
      (z + s • (x - z)) - F x) 2 (volume.restrict S) ≤ ε := by
  set η : Plane → ℝ := ρ.normed volume with hη
  have hηm : Measurable fun t => ENNReal.ofReal (η t) :=
    ENNReal.measurable_ofReal.comp ρ.continuous_normed.measurable
  set ν := (volume : Measure Plane).withDensity fun t => ENNReal.ofReal (η t) with hν
  have hP : IsProbabilityMeasure ν := ⟨by
    rw [hν, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed
        (Eventually.of_forall (ρ.nonneg_normed (μ := volume))), ρ.integral_normed,
      ENNReal.ofReal_one]⟩
  have hi : ∀ y, Integrable (fun t => F (y - t)) ν := fun y => by
    rw [hν, integrable_withDensity_iff_integrable_smul' hηm (by simp)]
    have hc : HasCompactSupport η := ρ.hasCompactSupport_normed
    refine ((hc.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane) ρ.continuous_normed
      (hF.locallyIntegrable one_le_two)) y).integrable.congr (Eventually.of_forall fun t => ?_)
    simp [hη, ENNReal.toReal_ofReal (ρ.nonneg_normed (μ := volume) t)]
  have e : (fun x => (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) (z + s • (x - z)) - F x) =
      fun x => ∫ t, (F (z + s • (x - z) - t) - F x) ∂ν := by
    funext x
    rw [integral_sub (hi _) (integrable_const _), hη, mollify_eq_integral]
    simp [hν, hη]
  rw [e]
  refine eLpNorm_integral_le (h := fun x t => F (z + s • (x - z) - t) - F x) ?_ ?_
  · exact (hFs.comp_measurable (by fun_prop)).sub (hFs.comp_measurable measurable_fst)
  · refine (ae_withDensity_iff hηm).2 (Eventually.of_forall fun t ht => h t ?_)
    have h1 : t ∈ Function.support η := fun h0 => ht (by simp [h0])
    rw [hη, ρ.support_normed_eq, mem_ball_zero_iff] at h1
    exact h1.trans_le hρ

end Spaces

open Spaces

theorem Bg.WeakPotential.proof : Bg.WeakPotential.Stmt := by
  intro z l hl F hF hcurl
  set Q := openSquare z l with hQ
  have hQm : MeasurableSet Q := (isOpen_openSquare z l).measurableSet
  have hQb : Bornology.IsBounded Q := isBounded_openSquare z l
  have hE : MemLp (Q.indicator F) 2 volume := (memLp_indicator_iff_restrict hQm).2 hF
  set F₀ : Plane → Plane := hE.aestronglyMeasurable.mk _ with hF₀
  have hF₀s : StronglyMeasurable F₀ := hE.aestronglyMeasurable.stronglyMeasurable_mk
  have hF₀m : MemLp F₀ 2 volume := hE.ae_eq hE.aestronglyMeasurable.ae_eq_mk
  have hF₀e : F₀ =ᵐ[volume.restrict Q] F :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae hE.aestronglyMeasurable.ae_eq_mk.symm)
      (indicator_ae_eq_restrict hQm)
  have key : ∀ n : ℕ, ∃ (v : Plane → ℝ) (G : Plane → Plane), IsH1 Q v G ∧
      eLpNorm (fun x => G x - F x) 2 (volume.restrict Q) ≤ (n : ℝ≥0∞)⁻¹ := fun n => by
    obtain ⟨δ, hδ, h⟩ := exists_eLpNorm_shift_sub_le hF₀m hQm hQb z (ε := (n : ℝ≥0∞)⁻¹) (by simp)
    set θ : ℝ := min (δ / 2) (1 / 2) with hθ
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ ≤ 1 / 2 := min_le_right _ _
    have hθδ : θ < δ := (min_le_left _ _).trans_lt (by linarith)
    have hr : 0 < min δ (θ * l / 4) := by positivity
    let ρ : ContDiffBump (0 : Plane) := ⟨min δ (θ * l / 4) / 2, min δ (θ * l / 4),
      by positivity, by linarith⟩
    have hρ1 : ρ.rOut ≤ δ := min_le_left _ _
    have hρ2 : ρ.rOut ≤ θ * l / 4 := min_le_right _ _
    set H := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F₀ with hH
    have hHc : ContDiff ℝ 1 H := ρ.hasCompactSupport_normed.contDiff_convolution_left _
      ρ.contDiff_normed (hF₀m.locallyIntegrable one_le_two)
    have hcurlH : ∀ x ∈ Q,
        (fderiv ℝ H (z + (1 - θ) • (x - z)) (EuclideanSpace.single 0 1)) 1 =
          (fderiv ℝ H (z + (1 - θ) • (x - z)) (EuclideanSpace.single 1 1)) 0 := fun x hx => by
      refine curl_mollify ρ (hF₀m.locallyIntegrable one_le_two) hF₀e hcurl fun y hy i => ?_
      have h1 : |(y - (z + (1 - θ) • (x - z))) i| ≤ θ * l / 4 := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        exact (PiLp.norm_apply_le _ i).trans (hy.trans hρ2)
      have h2 : y i - z i = (y - (z + (1 - θ) • (x - z))) i + (1 - θ) * (x i - z i) := by
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have h3 : |(1 - θ) * (x i - z i)| ≤ (1 - θ) * (l / 2) := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - θ)]
        exact mul_le_mul_of_nonneg_left (hx i).le (by linarith)
      rw [h2]
      refine (abs_add_le _ _).trans_lt ?_
      nlinarith [mul_pos hθ0 hl]
    have hA : ∀ x : Plane, HasFDerivAt (fun x => z + (1 - θ) • (x - z))
        ((1 - θ) • ContinuousLinearMap.id ℝ Plane) x := fun x =>
      (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z).const_smul (1 - θ)).const_add z
    have hd : ∀ x w, fderiv ℝ (fun x => H (z + (1 - θ) • (x - z))) x w =
        (1 - θ) • fderiv ℝ H (z + (1 - θ) • (x - z)) w := fun x w => by
      have h4 : fderiv ℝ (fun x => H (z + (1 - θ) • (x - z))) x = _ :=
        (((hHc.differentiable (by simp)) _).hasFDerivAt.comp x (hA x)).fderiv
      rw [h4]
      simp
    obtain ⟨v, hv⟩ := exists_isH1_of_curl_free z l
      (G := fun x => H (z + (1 - θ) • (x - z))) (hHc.comp (by fun_prop)) fun x hx => by
        rw [hd, hd, PiLp.smul_apply, PiLp.smul_apply, hcurlH x hx]
    refine ⟨v, _, hv, ?_⟩
    have h5 := eLpNorm_mollify_sub_le hF₀s hF₀m (S := Q) (z := z) (s := 1 - θ)
      (fun t ht => h (1 - θ) t (by rw [show 1 - θ - 1 = -θ by ring, abs_neg, abs_of_pos hθ0];
                                   exact hθδ) ht) ρ hρ1
    refine le_of_eq_of_le (eLpNorm_congr_ae ?_) h5
    filter_upwards [hF₀e] with x hx
    rw [hx]
  choose v G hv hG using key
  exact exists_isH1_of_tendsto hl hv hF
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) hG)

end PlanarDrift
