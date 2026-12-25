module

public import PlanarDrift.Proofs.Bg.Lipschitz.Hardy
public import PlanarDrift.Proofs.Bg.Dirichlet.Basic

/-! The equation `-Δw = g dist^{-s}` tested with functions of `H¹₀(U)`, and the energy bound, for
the target `Bg.LipLayer` (§8.2). -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace Gradient

namespace PlanarDrift.Lip

variable {U : Set Plane} {s : ℝ}

private theorem sq_half_rpow (x : Plane) :
    (infDist x Uᶜ ^ (-s / 2)) ^ 2 = infDist x Uᶜ ^ (-s) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul infDist_nonneg]
  norm_num

private theorem aesm_half : AEStronglyMeasurable (fun x => infDist x Uᶜ ^ (-s / 2))
    (volume.restrict U) :=
  (measurable_infDist.pow_const (-s / 2)).aestronglyMeasurable

private theorem memLp_half {g : Plane → ℝ} (hg : AEStronglyMeasurable g (volume.restrict U))
    (hi : IntegrableOn (fun x => g x ^ 2 * infDist x Uᶜ ^ (-s)) U) :
    MemLp (fun x => g x * infDist x Uᶜ ^ (-s / 2)) 2 (volume.restrict U) := by
  refine (memLp_two_iff_integrable_sq (hg.mul aesm_half)).2 (hi.congr (ae_of_all _ fun x => ?_))
  simp only [Pi.mul_apply, mul_pow, sq_half_rpow]

private theorem mul_half (g v : Plane → ℝ) (x : Plane) :
    ⟪g x * infDist x Uᶜ ^ (-s / 2), v x * infDist x Uᶜ ^ (-s / 2)⟫ =
      g x * infDist x Uᶜ ^ (-s) * v x := by
  rw [← sq_half_rpow, RCLike.inner_apply, conj_trivial]
  ring

/-- The inequality of Cauchy and Schwarz with the weight, and the integrability of the product. -/
theorem weighted_pair {g v : Plane → ℝ} (hg : AEStronglyMeasurable g (volume.restrict U))
    (hi : IntegrableOn (fun x => g x ^ 2 * infDist x Uᶜ ^ (-s)) U)
    (hv : AEStronglyMeasurable v (volume.restrict U))
    (hvi : IntegrableOn (fun x => infDist x Uᶜ ^ (-s) * v x ^ 2) U) :
    IntegrableOn (fun x => g x * infDist x Uᶜ ^ (-s) * v x) U ∧
    |∫ x in U, g x * infDist x Uᶜ ^ (-s) * v x| ≤
      √(∫ x in U, g x ^ 2 * infDist x Uᶜ ^ (-s)) *
        √(∫ x in U, infDist x Uᶜ ^ (-s) * v x ^ 2) := by
  have h1 := memLp_half hg hi
  have h2 := memLp_half (s := s) hv (hvi.congr (ae_of_all _ fun x => mul_comm _ _))
  have h3 := abs_integral_inner_le h1 h2
  have e (f : Plane → ℝ) (x : Plane) : ‖f x * infDist x Uᶜ ^ (-s / 2)‖ ^ 2 =
      f x ^ 2 * infDist x Uᶜ ^ (-s) := by
    rw [Real.norm_eq_abs, sq_abs, mul_pow, sq_half_rpow]
  simp only [mul_half, e] at h3
  refine ⟨(h1.integrable_mul h2).congr (ae_of_all _ fun x => ?_), ?_⟩
  · simp only [Pi.mul_apply]
    rw [← mul_half, RCLike.inner_apply, conj_trivial, mul_comm]
  · simpa only [mul_comm (infDist _ Uᶜ ^ (-s))] using h3

/-- The equation holds for test functions in `H¹₀(U)`. -/
theorem eqn_isH10 {C : ℝ} (hC : ∀ (v : Plane → ℝ) (p : Plane → Plane), IsH10 U v p →
      IntegrableOn (fun x => infDist x Uᶜ ^ (-s) * v x ^ 2) U ∧
      ∫ x in U, infDist x Uᶜ ^ (-s) * v x ^ 2 ≤ C * ∫ x in U, ‖p x‖ ^ 2)
    {g : Plane → ℝ} {r : Plane → Plane} (hg : AEStronglyMeasurable g (volume.restrict U))
    (hi : IntegrableOn (fun x => g x ^ 2 * infDist x Uᶜ ^ (-s)) U)
    (hr : MemLp r 2 (volume.restrict U))
    (eqn : ∀ φ, IsTest U φ →
      ∫ x in U, ⟪r x, ∇ φ x⟫ = ∫ x in U, g x * infDist x Uᶜ ^ (-s) * φ x)
    {v : Plane → ℝ} {p : Plane → Plane} (hv : IsH10 U v p) :
    ∫ x in U, ⟪r x, p x⟫ = ∫ x in U, g x * infDist x Uᶜ ^ (-s) * v x := by
  obtain ⟨φ, hφ, -, h2⟩ := hv.approx
  have hD := fun n => (hφ n).isH10.sub hv
  have ha := tendsto_integral_norm_sq_zero (fun n => (hD n).gradMemLp) h2
  have hb : Tendsto (fun n => √(∫ x in U, g x ^ 2 * infDist x Uᶜ ^ (-s)) *
      √(C * ∫ x in U, ‖(∇ (φ n) - p) x‖ ^ 2) + √(∫ x in U, ‖r x‖ ^ 2) *
      √(∫ x in U, ‖(∇ (φ n) - p) x‖ ^ 2)) atTop (𝓝 0) := by
    simpa using ((ha.const_mul C).sqrt.const_mul
      √(∫ x in U, g x ^ 2 * infDist x Uᶜ ^ (-s))).add (ha.sqrt.const_mul √(∫ x in U, ‖r x‖ ^ 2))
  have hle : |(∫ x in U, ⟪r x, p x⟫) - ∫ x in U, g x * infDist x Uᶜ ^ (-s) * v x| ≤ 0 := by
    refine ge_of_tendsto' hb fun n => ?_
    have w1 := weighted_pair hg hi hv.memLp.aestronglyMeasurable (hC v p hv).1
    have w2 := weighted_pair hg hi (hφ n).isH10.memLp.aestronglyMeasurable
      (hC _ _ (hφ n).isH10).1
    have w3 := weighted_pair hg hi (hD n).memLp.aestronglyMeasurable (hC _ _ (hD n)).1
    have w4 := abs_integral_inner_le hr (hD n).gradMemLp
    have e3 : ∫ x in U, g x * infDist x Uᶜ ^ (-s) * (φ n - v) x =
        (∫ x in U, g x * infDist x Uᶜ ^ (-s) * φ n x) -
          ∫ x in U, g x * infDist x Uᶜ ^ (-s) * v x := by
      rw [← integral_sub w2.1 w1.1]
      simp only [Pi.sub_apply, mul_sub]
    have e4 : ∫ x in U, ⟪r x, (∇ (φ n) - p) x⟫ =
        (∫ x in U, ⟪r x, ∇ (φ n) x⟫) - ∫ x in U, ⟪r x, p x⟫ := by
      rw [← integral_sub (DirichletAux.integrable_inner hr (hφ n).isH10.gradMemLp)
        (DirichletAux.integrable_inner hr hv.gradMemLp)]
      simp only [Pi.sub_apply, inner_sub_right]
    rw [e3] at w3
    rw [e4, eqn _ (hφ n)] at w4
    have w5 := w3.2.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hC _ _ (hD n)).2) (Real.sqrt_nonneg _))
    have a1 := abs_le.1 w5
    have a2 := abs_le.1 w4
    exact abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hle)

/-- The energy bound. -/
theorem energy_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (v : Plane → ℝ) (p : Plane → Plane), IsH10 U v p →
      IntegrableOn (fun x => infDist x Uᶜ ^ (-s) * v x ^ 2) U ∧
      ∫ x in U, infDist x Uᶜ ^ (-s) * v x ^ 2 ≤ C * ∫ x in U, ‖p x‖ ^ 2)
    {g w : Plane → ℝ} {r : Plane → Plane} (hg : AEStronglyMeasurable g (volume.restrict U))
    (hi : IntegrableOn (fun x => g x ^ 2 * infDist x Uᶜ ^ (-s)) U) (hw : IsH10 U w r)
    (eqn : ∀ φ, IsTest U φ →
      ∫ x in U, ⟪r x, ∇ φ x⟫ = ∫ x in U, g x * infDist x Uᶜ ^ (-s) * φ x) :
    ∫ x in U, ‖r x‖ ^ 2 ≤ C * ∫ x in U, g x ^ 2 * infDist x Uᶜ ^ (-s) := by
  have h1 := eqn_isH10 hC hg hi hw.gradMemLp eqn hw
  simp only [real_inner_self_eq_norm_sq] at h1
  have h2 := (weighted_pair hg hi hw.memLp.aestronglyMeasurable (hC w r hw).1).2
  rw [← h1] at h2
  have h3 := (le_abs_self _).trans (h2.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hC w r hw).2) (Real.sqrt_nonneg _)))
  have hQ : 0 ≤ ∫ x in U, ‖r x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hE : 0 ≤ ∫ x in U, g x ^ 2 * infDist x Uᶜ ^ (-s) :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg infDist_nonneg _)
  rcases hQ.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [← Real.sqrt_mul hE] at h3
    have h4 := (Real.le_sqrt' h0).1 h3
    nlinarith

end PlanarDrift.Lip
