module

public import PlanarDrift.Proofs.Process.Particle.Dynkin

/-! Proof of `Process.Moments.Stmt`: `𝐄 min(|X_h - x|, 1)⁴ ≤ M h²`. With one test function `u`,
equal to `|z|² - 1` in
the unit disk, the formula of Dynkin is used for `u(· - x)` and for `(1 + u(· - x))² - 1`. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PlanarDrift

universe u

namespace Particle

private theorem exists_square : ∃ u : Plane → ℝ, IsTest univ u ∧ u 0 = -1 ∧
    (∀ z, min ‖z‖ 1 ^ 2 ≤ 1 + u z) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖∇ u z‖ ^ 2 ≤ C * (1 + u z) := by
  obtain ⟨χ, hχ, h01, h1, h2⟩ := exists_cutoff
  have hq : ContDiff ℝ (⊤ : ℕ∞) fun z : Plane => ‖z‖ ^ 2 - 1 :=
    (contDiff_norm_sq ℝ).sub contDiff_const
  have hu : IsTest univ fun z => χ z * (‖z‖ ^ 2 - 1) := hχ.smooth_mul' hq
  have hlow : ∀ z, min ‖z‖ 1 ^ 2 ≤ 1 + χ z * (‖z‖ ^ 2 - 1) := by
    intro z
    obtain ⟨ha, hb⟩ := h01 z
    rcases le_total ‖z‖ 1 with h | h
    · rw [min_eq_left h, h1 z h]; linarith
    · rw [min_eq_right h]
      have : 0 ≤ χ z * (‖z‖ ^ 2 - 1) := mul_nonneg ha (by nlinarith)
      linarith
  obtain ⟨C, hC, hb⟩ := exists_bound hu
  refine ⟨_, hu, by simp [h1 0 (by simp)], hlow, 4 + C ^ 2, by positivity, fun z => ?_⟩
  rcases lt_or_ge ‖z‖ 1 with h | h
  · have he : (fun z => χ z * (‖z‖ ^ 2 - 1)) =ᶠ[𝓝 z] fun z => ‖z‖ ^ 2 - 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      rw [h1 y (le_of_lt hy), one_mul]
    have hd : HasFDerivAt (fun z : Plane => ‖z‖ ^ 2 - 1) (2 • innerSL ℝ z) z :=
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const 1
    have hg : ∇ (fun z => χ z * (‖z‖ ^ 2 - 1)) z = (2 : ℝ) • z := by
      refine ext_inner_right ℝ fun v => ?_
      rw [gradient, InnerProductSpace.toDual_symm_apply, he.fderiv_eq, hd.fderiv,
        real_inner_smul_left]
      simp
    rw [hg, norm_smul, h1 z h.le, mul_pow]
    norm_num
    nlinarith [sq_nonneg (C * ‖z‖), sq_nonneg ‖z‖]
  · have h3 := hlow z
    rw [min_eq_right h, one_pow] at h3
    calc _ ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb z).2.1 2
      _ ≤ (4 + C ^ 2) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- An upper bound of `∫₀ʰ` by the length of the interval times a bound of the integrand. -/
private theorem integral_le_mul (κ : Kernel ℝ≥0 Plane) [IsFiniteKernel κ] {f : Plane → ℝ}
    (hf : Measurable f) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |f x| ≤ C) (h : ℝ≥0) {K : ℝ}
    (hK : ∀ s : ℝ≥0, s ≤ h → ∫ y, f y ∂(κ s) ≤ K) :
    ∫ s in (0 : ℝ)..h, ∫ y, f y ∂(κ s.toNNReal) ≤ K * h := by
  obtain ⟨D, hD⟩ := exists_abs_integral_le κ hC0 hC
  have hi : IntervalIntegrable (fun s : ℝ => ∫ y, f y ∂(κ s.toNNReal)) volume 0 h :=
    (intervalIntegrable_const (c := D)).mono_fun (measurable_integral κ hf).aestronglyMeasurable
      (.of_forall fun s => (hD _).trans (le_abs_self _))
  refine (intervalIntegral.integral_mono_on h.coe_nonneg hi intervalIntegrable_const
    fun s hs => hK _ (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

theorem exists_moment_bound (η : ℝ) : ∃ M : ℝ≥0, ∀ (β : Plane → Plane) (x : Plane)
    (κ : Kernel ℝ≥0 Plane), IsMarkovKernel κ → Measurable β → (∀ x, ‖β x‖ ≤ 1) →
    IsFlow η β (Measure.dirac x) κ → ∀ h : ℝ≥0,
      ∫⁻ y, min (edist y x) 1 ^ 4 ∂(κ h) ≤ M * (h : ℝ≥0∞) ^ 2 := by
  obtain ⟨u, hu, hu0, hlow, C, hC0, hC⟩ := exists_square
  obtain ⟨D, hD0, hD⟩ := exists_generator_affine_bound hu η
  set A : ℝ := D * 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set K : ℝ := (2 * A + 2 * C) * A with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K.toNNReal, fun β x κ _ hβ hβ1 hf h => ?_⟩
  set v : Plane → ℝ := fun y => u ((1 : ℝ) • (y - x)) with hv
  have hvt : IsTest univ v := isTest_comp hu x one_ne_zero
  have hvx : v x = -1 := by simp [hv, hu0]
  have hv1 : ∀ y, min (dist y x) 1 ^ 2 ≤ 1 + v y := fun y => by
    have := hlow ((1 : ℝ) • (y - x))
    rwa [one_smul, ← dist_eq_norm, ← one_smul ℝ (y - x)] at this
  have hv0 : ∀ y, 0 ≤ 1 + v y := fun y => (by positivity : (0 : ℝ) ≤ _).trans (hv1 y)
  have hgv : ∀ y, |generator η β v y| ≤ A := fun y => by
    have := hD β hβ1 x 1 y
    norm_num at this
    simpa [hv, hA] using this
  have hgr : ∀ y, ‖∇ v y‖ ^ 2 ≤ C * (1 + v y) := fun y => by
    rw [hv, gradient_comp_affine hu.contDiff, one_smul]
    exact hC _
  have hmv := measurable_generator (η := η) hvt.contDiff hβ
  have hiv : ∀ s : ℝ≥0, Integrable (fun y => 1 + v y) (κ s) := fun s =>
    (integrable_const _).add (integrable_test _ hvt)
  -- the second moment
  have h2 : ∀ s : ℝ≥0, ∫ y, (1 + v y) ∂(κ s) ≤ A * s := by
    intro s
    rw [integral_add (integrable_const _) (integrable_test _ hvt), hf v hvt s, integral_dirac, hvx]
    have := integral_le_mul κ hmv hA0 hgv s (K := A) fun t _ =>
      (le_abs_self _).trans ((norm_integral_le_of_norm_le_const (f := generator η β v) (C := A)
        (.of_forall fun y => hgv y)).trans (by simp))
    simpa using this
  -- the fourth moment
  set w : Plane → ℝ := (fun y => v y * v y) + fun y => 2 * v y with hw
  have hvv : IsTest univ fun y => v y * v y := hvt.smooth_mul hvt.contDiff
  have hwt : IsTest univ w := hvv.add (hvt.const_mul 2)
  have hwe : ∀ y, 1 + w y = (1 + v y) ^ 2 := fun y => by
    simp only [hw, Pi.add_apply]; ring
  have hgw : ∀ y, generator η β w y = 2 * (1 + v y) * generator η β v y + 2 * ‖∇ v y‖ ^ 2 := by
    intro y
    rw [hw, generator_add hvv.contDiff (hvt.const_mul 2).contDiff, generator_mul hvt.contDiff
      hvt.contDiff, generator_const_mul hvt.contDiff, real_inner_self_eq_norm_sq]
    ring
  have hgw1 : ∀ y, generator η β w y ≤ (2 * A + 2 * C) * (1 + v y) := by
    intro y
    rw [hgw]
    have h3 : 2 * (1 + v y) * generator η β v y ≤ 2 * (1 + v y) * A :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hgv y)) (by linarith [hv0 y])
    linarith [hgr y]
  obtain ⟨E, hE0, hE⟩ := exists_generator_bound hwt η
  have hmw := measurable_generator (η := η) hwt.contDiff hβ
  have h4 : ∫ y, (1 + w y) ∂(κ h) ≤ K * h ^ 2 := by
    rw [integral_add (integrable_const _) (integrable_test _ hwt), hf w hwt h, integral_dirac]
    have h5 := integral_le_mul κ hmw hE0 (hE β hβ1) h (K := K * h) fun t ht => by
      calc ∫ y, generator η β w y ∂(κ t) ≤ ∫ y, (2 * A + 2 * C) * (1 + v y) ∂(κ t) :=
            integral_mono (integrable_generator _ hwt hβ hβ1) ((hiv t).const_mul _) hgw1
        _ = (2 * A + 2 * C) * ∫ y, (1 + v y) ∂(κ t) := integral_const_mul _ _
        _ ≤ (2 * A + 2 * C) * (A * h) := by
            refine mul_le_mul_of_nonneg_left ((h2 t).trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hA0
        _ = K * h := by rw [hK]; ring
    have h6 : w x = -1 := by simp only [hw, Pi.add_apply, hvx]; norm_num
    simp only [integral_const, probReal_univ, smul_eq_mul, h6]
    nlinarith
  calc ∫⁻ y, min (edist y x) 1 ^ 4 ∂(κ h) ≤ ∫⁻ y, ENNReal.ofReal (1 + w y) ∂(κ h) := by
        refine lintegral_mono fun y => ?_
        have h7 : min (edist y x) 1 = ENNReal.ofReal (min (dist y x) 1) := by
          rw [edist_dist, ENNReal.ofReal_min, ENNReal.ofReal_one]
        rw [h7, ← ENNReal.ofReal_pow (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hwe]
        calc min (dist y x) 1 ^ 4 = (min (dist y x) 1 ^ 2) ^ 2 := by ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (hv1 y) 2
    _ = ENNReal.ofReal (∫ y, (1 + w y) ∂(κ h)) := by
        refine (ofReal_integral_eq_lintegral_ofReal ((integrable_const _).add
          (integrable_test _ hwt)) (.of_forall fun y => ?_)).symm
        change 0 ≤ 1 + w y
        rw [hwe]; positivity
    _ ≤ ENNReal.ofReal (K * h ^ 2) := ENNReal.ofReal_le_ofReal h4
    _ = K.toNNReal * (h : ℝ≥0∞) ^ 2 := by
        rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_pow h.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        rfl

end Particle

theorem Process.Moments.proof : Process.Moments.Stmt.{u} := by
  intro Ω _ b η T hb hb1 hT hG
  have := hT.isMarkovKernel
  obtain ⟨M, hM⟩ := Particle.exists_moment_bound η
  refine ⟨M, fun ω h x => ?_⟩
  let κ : Kernel ℝ≥0 Plane := T.comap (fun t => ((ω, t), x)) (Particle.measurable_time ω x)
  refine hM (b ω) x κ (Kernel.IsMarkovKernel.comap _ _) (hb.comp measurable_prodMk_left) (hb1 ω)
    (fun φ hφ t => ?_) h
  rw [integral_dirac]
  exact hG φ hφ ω x t

end PlanarDrift
