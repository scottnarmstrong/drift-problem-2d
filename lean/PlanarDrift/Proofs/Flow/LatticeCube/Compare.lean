module

public import PlanarDrift.Proofs.Flow.CouplingB.SlopeBounds

/-! The comparison of a sum over the points of `ℤ²` with `|x| > 10ℓ` and an integral over the plane,
for a function with the bounds of §7.6, as in `CouplingB.exists_sum_slopeDiff`. For
`Flow.LatticeCube.Stmt`. -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift.LatticeCube

open Kernels CouplingB

/-- The bounds of §7.6: `|F| ≤ D q e^{-t|x|/2}` and `|∇F| ≤ D |x|⁻¹ q e^{-t|x|/2}`, with
`q = 1 + 2 (t|x|)^{-1/2}`. -/
@[expose] def IsSlopeLike (D t : ℝ) (F : Plane → ℝ) : Prop :=
  ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ F x ∧
    |F x| ≤ D * ((1 + 2 / √(t * ‖x‖)) * Real.exp (-(t * ‖x‖ / 2))) ∧
    ‖fderiv ℝ F x‖ ≤ D * (‖x‖⁻¹ * (1 + 2 / √(t * ‖x‖)) * Real.exp (-(t * ‖x‖ / 2)))

theorem IsSlopeLike.integrable {D t : ℝ} {F : Plane → ℝ} (ht : 0 < t) (h : IsSlopeLike D t F) :
    Integrable F := by
  have h1 := integrable_norm_rpow_mul_exp (a := 0) (c := t / 2) (by norm_num) (by positivity)
  have h2 := (integrable_norm_rpow_mul_exp (a := 1 / 2) (c := t / 2) (by norm_num)
    (by positivity)).const_mul (2 / √t)
  have hm : AEStronglyMeasurable F volume := by
    have hc : ContinuousOn F {0}ᶜ := fun x hx => (h x hx).1.continuousAt.continuousWithinAt
    have := hc.aestronglyMeasurable (μ := volume) (measurableSet_singleton _).compl
    rwa [Measure.restrict_eq_self_of_ae_mem (s := {0}ᶜ) Kernels.ae_ne_zero] at this
  refine ((h1.add h2).const_mul D).mono' hm ?_
  filter_upwards [Kernels.ae_ne_zero] with x hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine (h x hx).2.1.trans (le_of_eq ?_)
  have e : ‖x‖ ^ (-(1 / 2) : ℝ) = (√‖x‖)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx0.le]
  simp only [Pi.add_apply, e, neg_zero, Real.rpow_zero, Real.sqrt_mul ht.le]
  rw [show t / 2 * ‖x‖ = t * ‖x‖ / 2 by ring]
  field_simp

/-- The sum over the points with `|x| > 10ℓ` and the integral. -/
theorem exists_sum_compare : ∃ M : ℝ, 0 < M ∧ ∀ (F : Plane → ℝ) (C δ t : ℝ) (ℓ : ℕ), 0 ≤ C →
    0 ≤ δ → 0 < t → 1 ≤ ℓ → IsSlopeLike (C * δ) t F →
    |∑' x, {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
        (fun x => F (latticePoint x)) x - ∫ x, F x| ≤ M * C * ℓ * (δ / t) := by
  have hI0 : 0 ≤ ∫ x, slopeMajorant 1 x :=
    integral_nonneg fun x => slopeMajorant_nonneg 1 x
  refine ⟨44 * (∫ x, slopeMajorant 1 x) + 1, by positivity,
    fun F C δ t ℓ hC hδ ht0 hℓ h => ?_⟩
  obtain ⟨i2, e2⟩ := integral_slopeMajorant ht0
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  set D := 4 * (11 * ℓ) * C * δ with hD
  have hD0 : 0 ≤ D := by positivity
  have s2 := (cell_compare
    (a := {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
      fun x => F (latticePoint x)) (F := F)
    (M := fun x => D * slopeMajorant t x) (h.integrable ht0) (i2.const_mul D) (by
      filter_upwards [Kernels.ae_ne_zero] with y hy
      have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
      set p := latticePoint (nearest y) with hp
      have hpy : ‖p - y‖ ≤ 1 := norm_nearest_sub_le y
      set q := 1 + 2 / √(t * ‖y‖) with hq
      have hq1 : 1 ≤ q := by rw [hq]; linarith [show 0 ≤ 2 / √(t * ‖y‖) by positivity]
      by_cases hfar : 10 * (ℓ : ℝ) < ‖p‖
      · rw [indicator_of_mem (show nearest y ∈ {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}
          from hfar)]
        have hyn : 9 ≤ ‖y‖ := by linarith [norm_sub_norm_le p y]
        have hz : ∀ z ∈ segment ℝ y p, ‖y‖ / 2 ≤ ‖z‖ ∧ z ≠ 0 := by
          intro z hz
          have h1 : ‖z - y‖ ≤ 1 := by
            have h0 : segment ℝ y p ⊆ Metric.closedBall y 1 :=
              (convex_closedBall y 1).segment_subset (Metric.mem_closedBall_self zero_le_one)
                (by rwa [Metric.mem_closedBall, dist_eq_norm])
            simpa [dist_eq_norm] using h0 hz
          have h2 : ‖y‖ / 2 ≤ ‖z‖ := by
            have := norm_sub_norm_le y z
            rw [norm_sub_rev] at this
            linarith
          exact ⟨h2, norm_pos_iff.1 (by linarith)⟩
        have hb : ∀ z ∈ segment ℝ y p, ‖fderiv ℝ (F) z‖ ≤
            C * δ * (4 * slopeMajorant t y) := by
          intro z hzs
          obtain ⟨z1, z2⟩ := hz z hzs
          refine (h z z2).2.2.trans ?_
          have hz0 : 0 < ‖z‖ := norm_pos_iff.2 z2
          have k1 : ‖z‖⁻¹ ≤ 2 * ‖y‖⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hy0, inv_mul_le_iff₀ hz0]; linarith
          have k2 : 1 + 2 / √(t * ‖z‖) ≤ 2 * q := by
            have j1 : √(t * ‖y‖) ≤ 2 * √(t * ‖z‖) := by
              rw [← Real.sqrt_sq (zero_le_two (α := ℝ)), ← Real.sqrt_mul (by positivity)]
              refine Real.sqrt_le_sqrt ?_
              nlinarith
            have j2 : 2 / √(t * ‖z‖) ≤ 2 * (2 / √(t * ‖y‖)) := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              linarith
            rw [hq]; linarith
          have k3 : Real.exp (-(t * ‖z‖ / 2)) ≤ Real.exp (-(t * ‖y‖ / 4)) := by
            refine Real.exp_le_exp.2 ?_
            nlinarith
          calc _ ≤ C * δ * (2 * ‖y‖⁻¹ * (2 * q) * Real.exp (-(t * ‖y‖ / 4))) := by gcongr
            _ = _ := by rw [slopeMajorant, ← hq]; ring
        have h3 := (convex_segment y p).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (fun z hzs => (h z (hz z hzs).2).1) hb (left_mem_segment ℝ y p)
          (right_mem_segment ℝ y p)
        rw [Real.norm_eq_abs] at h3
        have hm := slopeMajorant_nonneg t y
        calc _ ≤ _ := h3
          _ ≤ C * δ * (4 * slopeMajorant t y) * 1 := by gcongr
          _ ≤ C * δ * (4 * slopeMajorant t y) * (11 * ℓ) := by gcongr; linarith
          _ = _ := by rw [hD]; ring
      · rw [indicator_of_notMem (show nearest y ∉ {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}
          from hfar), zero_sub, abs_neg]
        have hyn : ‖y‖ ≤ 11 * ℓ := by
          have := norm_sub_norm_le y p
          rw [norm_sub_rev] at this
          linarith [not_lt.1 hfar]
        have k1 : 1 ≤ 11 * ℓ * ‖y‖⁻¹ := by rw [← div_eq_mul_inv, one_le_div hy0]; exact hyn
        have k3 : Real.exp (-(t * ‖y‖ / 2)) ≤ Real.exp (-(t * ‖y‖ / 4)) := by
          refine Real.exp_le_exp.2 ?_
          have : 0 ≤ t * ‖y‖ := by positivity
          linarith
        calc _ ≤ _ := (h y hy).2.1
          _ ≤ C * δ * (q * Real.exp (-(t * ‖y‖ / 4))) * 1 := by rw [mul_one]; gcongr
          _ ≤ C * δ * (q * Real.exp (-(t * ‖y‖ / 4))) * (4 * (11 * ℓ * ‖y‖⁻¹)) := by
              gcongr; linarith
          _ = _ := by rw [hD, slopeMajorant, ← hq]; ring)).2
  rw [integral_const_mul, e2] at s2
  refine s2.trans ?_
  have : 0 ≤ C * (ℓ * (δ / t)) := by positivity
  calc _ = 44 * (∫ x, slopeMajorant 1 x) * (C * (ℓ * (δ / t))) := by rw [hD]; ring
    _ ≤ (44 * (∫ x, slopeMajorant 1 x) + 1) * (C * (ℓ * (δ / t))) := by gcongr; linarith
    _ = _ := by ring

end PlanarDrift.LatticeCube
