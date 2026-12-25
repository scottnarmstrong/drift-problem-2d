module

public import PlanarDrift.Proofs.Bg.Kernels.YukawaBasic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The convolution of the heat kernel with a bounded function, and the identity
`∫ yukawa θ z (θ u - Δu)(z) dz = u(0)` for a function `u` with bounded derivatives, towards
`Bg.YukawaConv` (§5.1, §11.1). -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Kernels

/-- A Gaussian majorant of a derivative of the heat kernel, for all times near `t` and all points
near `z`. -/
theorem heat_majorant (n : ℕ) {t : ℝ} (ht : 0 < t) : ∃ g : Plane → ℝ, Integrable g ∧
    ∀ s ∈ Ioo (t / 2) (2 * t), ∀ z z' : Plane, ‖z' - z‖ < 1 →
      ‖iteratedFDeriv ℝ n (heat s) z'‖ ≤ g z := by
  obtain ⟨C, hC, hb⟩ := exists_iteratedFDeriv_heat_le n
  refine ⟨fun z => C * (t / 2) ^ (-(1 + (n : ℝ) / 2)) * Real.exp (1 / (16 * t)) *
    (4 * Real.pi * (8 * t)) * heat (8 * t) z, (integrable_heat (by positivity)).const_mul _,
    fun s hs z z' hz => (hb s z' (by linarith [hs.1])).trans ?_⟩
  have hs0 : 0 < s := by linarith [hs.1]
  have hp := Real.pi_pos.ne'
  have e : C * (t / 2) ^ (-(1 + (n : ℝ) / 2)) * Real.exp (1 / (16 * t)) *
      (4 * Real.pi * (8 * t)) * heat (8 * t) z = C * (t / 2) ^ (-(1 + (n : ℝ) / 2)) *
        Real.exp (1 / (16 * t) + -(‖z‖ ^ 2 / (32 * t))) := by
    unfold heat
    rw [Real.exp_add, show 4 * (8 * t) = 32 * t by ring]
    field_simp
  refine le_of_le_of_eq ?_ e.symm
  have h1 : ‖z‖ ≤ ‖z'‖ + 1 := by
    have := norm_sub_norm_le z z'
    rw [norm_sub_rev] at this; linarith
  have h2 : ‖z‖ ^ 2 ≤ 2 * ‖z'‖ ^ 2 + 2 :=
    (pow_le_pow_left₀ (norm_nonneg z) h1 2).trans (by linarith only [two_mul_le_add_sq ‖z'‖ 1])
  have h3 : ‖z'‖ ^ 2 / (16 * t) ≤ ‖z'‖ ^ 2 / (8 * s) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hs.2])
  have h4 : ‖z‖ ^ 2 / (32 * t) ≤ ‖z'‖ ^ 2 / (16 * t) + 1 / (16 * t) := by
    calc _ ≤ (2 * ‖z'‖ ^ 2 + 2) / (32 * t) := by gcongr
      _ = _ := by field_simp; ring
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC.le) (Real.exp_le_exp.2 (by linarith))
    (Real.exp_pos _).le (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hs.1.le (by linarith [n.cast_nonneg (α := ℝ)])

theorem mem_Ioo_self {t : ℝ} (ht : 0 < t) : t ∈ Ioo (t / 2) (2 * t) :=
  ⟨by linarith, by linarith⟩

/-- A derivative of the heat kernel, composed with a continuous map, is measurable. -/
private theorem aestronglyMeasurable_iteratedFDeriv_heat (n : ℕ) (t : ℝ) {f : Plane → Plane}
    (hf : Continuous f) :
    AEStronglyMeasurable (fun x => iteratedFDeriv ℝ n (heat t) (f x)) volume := by
  -- Without this the instance search for the space of multilinear maps takes seconds.
  have : SecondCountableTopologyEither Plane (Plane [×n]→L[ℝ] ℝ) :=
    secondCountableTopologyEither_of_left _ _
  exact (((contDiff_heat t).continuous_iteratedFDeriv
    (by exact_mod_cast le_top)).comp hf).aestronglyMeasurable

theorem integrable_iteratedFDeriv_heat (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (iteratedFDeriv ℝ n (heat t)) := by
  obtain ⟨g, hg, h⟩ := heat_majorant n ht
  exact hg.mono' (aestronglyMeasurable_iteratedFDeriv_heat n t continuous_id)
    (.of_forall fun z => h t (mem_Ioo_self ht) z z (by simp))

theorem iteratedFDeriv_mul_heat_sub (n : ℕ) (t c : ℝ) (x y : Plane) :
    iteratedFDeriv ℝ n (fun x => c * heat t (x - y)) x =
      c • iteratedFDeriv ℝ n (heat t) (x - y) := by
  have h : ContDiffAt ℝ n (fun x => heat t (x - y)) x :=
    (((contDiff_heat t).comp (contDiff_id.sub contDiff_const)).of_le
      (by exact_mod_cast le_top)).contDiffAt
  rw [← iteratedFDeriv_comp_sub]
  exact iteratedFDeriv_const_smul_apply' (a := c) h

/-- The convolution of the heat kernel with a bounded function is smooth. -/
theorem smoothFamily_heat_conv {t : ℝ} (ht : 0 < t) {h : Plane → ℝ} {B : ℝ}
    (hm : AEStronglyMeasurable h volume) (hB : ∀ᵐ x, |h x| ≤ B) :
    SmoothFamily volume (fun y x => h y * heat t (x - y)) (univ : Set Plane) where
  contDiff y := contDiff_const.mul ((contDiff_heat t).comp (contDiff_id.sub contDiff_const))
  meas n x _ := by
    simp_rw [iteratedFDeriv_mul_heat_sub]
    exact hm.smul (aestronglyMeasurable_iteratedFDeriv_heat n t (by fun_prop))
  bound n x _ := by
    obtain ⟨g, hg, hb⟩ := heat_majorant n ht
    refine ⟨1, one_pos, fun y => B * g (x - y), (hg.comp_sub_left x).const_mul B, ?_⟩
    filter_upwards [hB] with y hy x' hx'
    rw [iteratedFDeriv_mul_heat_sub, norm_smul]
    refine mul_le_mul hy (hb t (mem_Ioo_self ht) _ _ ?_) (norm_nonneg _) ((abs_nonneg _).trans hy)
    rwa [sub_sub_sub_cancel_right, ← dist_eq_norm]

/-- All derivatives exist and are bounded. -/
structure BddSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Plane → E) :
    Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) u
  bound : ∀ n : ℕ, ∃ M, ∀ x, ‖iteratedFDeriv ℝ n u x‖ ≤ M

theorem fderiv_fderiv_apply {u : Plane → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x v : Plane) :
    fderiv ℝ (fun y => fderiv ℝ u y v) x v = fderiv ℝ (fderiv ℝ u) x v v := by
  have h0 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero x
  rw [fderiv_clm_apply h0 (differentiableAt_const v)]; simp

theorem norm_fderiv_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Plane → E)
    (x v : Plane) : ‖fderiv ℝ u x v‖ ≤ ‖iteratedFDeriv ℝ 1 u x‖ * ‖v‖ := by
  rw [norm_iteratedFDeriv_one]
  exact (fderiv ℝ u x).le_opNorm v

theorem norm_fderiv_fderiv_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Plane → E) (x v : Plane) :
    ‖fderiv ℝ (fderiv ℝ u) x v v‖ ≤ ‖iteratedFDeriv ℝ 2 u x‖ * (‖v‖ * ‖v‖) := by
  have h := (iteratedFDeriv ℝ 2 u x).le_opNorm ![v, v]
  rw [iteratedFDeriv_two_apply] at h
  simpa [Fin.prod_univ_two] using h

theorem norm_laplacian_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Plane → E)
    (x : Plane) : ‖Δ u x‖ ≤ 2 * ‖iteratedFDeriv ℝ 2 u x‖ := by
  rw [Basic.laplacian_eq_sum, Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  have h (i : Fin 2) := norm_fderiv_fderiv_apply_le u x (EuclideanSpace.single i 1)
  simp only [PiLp.norm_single, norm_one, mul_one] at h
  linarith [h 0, h 1]

/-- Integration by parts, twice, in one direction. -/
private theorem integral_heat_mul_second {t : ℝ} (ht : 0 < t) {u : Plane → ℝ} (hu : BddSmooth u)
    (v : Plane) :
    Integrable (fun z => heat t z * fderiv ℝ (fderiv ℝ u) z v v) ∧
    Integrable (fun z => fderiv ℝ (fderiv ℝ (heat t)) z v v * u z) ∧
    ∫ z, heat t z * fderiv ℝ (fderiv ℝ u) z v v =
      ∫ z, fderiv ℝ (fderiv ℝ (heat t)) z v v * u z := by
  have hh := contDiff_heat t
  have cd : ∀ {w : Plane → ℝ}, ContDiff ℝ (⊤ : ℕ∞) w →
      ContDiff ℝ (⊤ : ℕ∞) fun y => fderiv ℝ w y v := fun hw =>
    (hw.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
  obtain ⟨M0, h0⟩ := hu.bound 0
  obtain ⟨M1, h1⟩ := hu.bound 1
  obtain ⟨M2, h2⟩ := hu.bound 2
  have b0 : ∀ z, ‖u z‖ ≤ M0 := fun z => by simpa using h0 z
  have b1 : ∀ z, ‖fderiv ℝ u z v‖ ≤ M1 * ‖v‖ := fun z =>
    (norm_fderiv_apply_le u z v).trans (by gcongr; exact h1 z)
  have b2 : ∀ z, ‖fderiv ℝ (fun y => fderiv ℝ u y v) z v‖ ≤ M2 * (‖v‖ * ‖v‖) := fun z => by
    rw [fderiv_fderiv_apply hu.contDiff]
    exact (norm_fderiv_fderiv_apply_le u z v).trans (by gcongr; exact h2 z)
  have i0 := integrable_heat ht
  have i1 : Integrable fun z => fderiv ℝ (heat t) z v :=
    ((integrable_iteratedFDeriv_heat 1 ht).norm.mul_const ‖v‖).mono'
      (cd hh).continuous.aestronglyMeasurable (.of_forall fun z => norm_fderiv_apply_le _ z v)
  have i2 : Integrable fun z => fderiv ℝ (fun y => fderiv ℝ (heat t) y v) z v :=
    ((integrable_iteratedFDeriv_heat 2 ht).norm.mul_const (‖v‖ * ‖v‖)).mono'
      (cd (cd hh)).continuous.aestronglyMeasurable (.of_forall fun z => by
        rw [fderiv_fderiv_apply hh]; exact norm_fderiv_fderiv_apply_le _ z v)
  have c0 := hu.contDiff.continuous.aestronglyMeasurable (μ := (volume : Measure Plane))
  have c1 := (cd hu.contDiff).continuous.aestronglyMeasurable (μ := (volume : Measure Plane))
  have c2 := (cd (cd hu.contDiff)).continuous.aestronglyMeasurable
    (μ := (volume : Measure Plane))
  have e1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
    (f := heat t) (g := fun y => fderiv ℝ u y v) (v := v) (i1.mul_bdd c1 (.of_forall b1))
    (i0.mul_bdd c2 (.of_forall b2)) (i0.mul_bdd c1 (.of_forall b1))
    (fun x _ => hh.differentiable (by simp) x)
    (fun x _ => (cd hu.contDiff).differentiable (by simp) x)
  have e2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
    (f := fun y => fderiv ℝ (heat t) y v) (g := u) (v := v) (i2.mul_bdd c0 (.of_forall b0))
    (i1.mul_bdd c1 (.of_forall b1)) (i1.mul_bdd c0 (.of_forall b0))
    (fun x _ => (cd hh).differentiable (by simp) x)
    (fun x _ => hu.contDiff.differentiable (by simp) x)
  have k1 := i0.mul_bdd c2 (.of_forall b2)
  have k2 := i2.mul_bdd c0 (.of_forall b0)
  simp only [fderiv_fderiv_apply hu.contDiff, fderiv_fderiv_apply hh] at e1 e2 k1 k2
  exact ⟨k1, k2, by rw [e1, e2, neg_neg]⟩

theorem integral_heat_mul_laplacian {t : ℝ} (ht : 0 < t) {u : Plane → ℝ} (hu : BddSmooth u) :
    ∫ z, heat t z * Δ u z = ∫ z, Δ (heat t) z * u z := by
  simp only [Basic.laplacian_eq_sum, Fin.sum_univ_two, mul_add, add_mul]
  have h (i : Fin 2) := integral_heat_mul_second ht hu (EuclideanSpace.single i 1)
  rw [integral_add (h 0).1 (h 1).1, integral_add (h 0).2.1 (h 1).2.1, (h 0).2.2, (h 1).2.2]

theorem hasDerivAt_integral_heat_mul {t : ℝ} (ht : 0 < t) {u : Plane → ℝ} (hu : BddSmooth u) :
    HasDerivAt (fun s => ∫ z, heat s z * u z) (∫ z, heat t z * Δ u z) t := by
  obtain ⟨M0, h0⟩ := hu.bound 0
  have b0 : ∀ z, ‖u z‖ ≤ M0 := fun z => by simpa using h0 z
  have c0 := hu.contDiff.continuous.aestronglyMeasurable (μ := (volume : Measure Plane))
  obtain ⟨g, hg, hb⟩ := heat_majorant 2 ht
  rw [integral_heat_mul_laplacian ht hu]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s z => heat s z * u z)
    (F' := fun s z => Δ (heat s) z * u z) (bound := fun z => 2 * g z * M0)
    (Ioo_mem_nhds (mem_Ioo_self ht).1 (mem_Ioo_self ht).2)
    (.of_forall fun s => (continuous_heat s).aestronglyMeasurable.mul c0)
    ((integrable_heat ht).mul_bdd c0 (.of_forall b0))
    ((Basic.continuous_laplacian (contDiff_heat t)).aestronglyMeasurable.mul c0)
    (.of_forall fun z s hs => ?_) ((hg.const_mul 2).mul_const M0)
    (.of_forall fun z s hs => ?_)).2
  · rw [norm_mul]
    have h1 := hb s hs z z (by simp)
    have h2 := norm_laplacian_le (heat s) z
    have h3 : ‖Δ (heat s) z‖ ≤ 2 * g z := by linarith
    exact mul_le_mul h3 (b0 z) (norm_nonneg _) ((norm_nonneg _).trans h3)
  · exact (hasDerivAt_heat (by linarith [hs.1]) z).mul_const (u z)

/-- Fubini's theorem for the kernel and a bounded function. -/
theorem integral_yukawa_mul {θ : ℝ} (hθ : 0 < θ) {w : Plane → ℝ} {M : ℝ}
    (hw : AEStronglyMeasurable w volume) (hM : ∀ᵐ z, ‖w z‖ ≤ M) :
    IntegrableOn (fun t => Real.exp (-(θ * t)) * ∫ z, heat t z * w z) (Ioi 0) ∧
    ∫ z, yukawa θ z * w z = ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) * ∫ z, heat t z * w z := by
  have hi : Integrable (fun p : ℝ × Plane => Real.exp (-(θ * p.1)) * heat p.1 p.2 * w p.2)
      ((volume.restrict (Ioi 0)).prod volume) :=
    (integrable_prod_heat hθ).mul_bdd hw.comp_snd
      (Measure.quasiMeasurePreserving_snd.ae hM)
  simp_rw [← integral_const_mul, ← mul_assoc]
  refine ⟨hi.integral_prod_left, ?_⟩
  unfold yukawa
  simp_rw [← integral_mul_const]
  exact (integral_integral_swap (f := fun t x => Real.exp (-(θ * t)) * heat t x * w x) hi).symm

/-- The kernel inverts `θ - Δ` on the functions with bounded derivatives. -/
theorem integral_yukawa_mul_apply {θ : ℝ} (hθ : 0 < θ) {u : Plane → ℝ} (hu : BddSmooth u) :
    ∫ z, yukawa θ z * (θ * u z - Δ u z) = u 0 := by
  obtain ⟨M0, h0⟩ := hu.bound 0
  obtain ⟨M2, h2⟩ := hu.bound 2
  have b0 : ∀ z, ‖u z‖ ≤ M0 := fun z => by simpa using h0 z
  have b2 : ∀ z, ‖Δ u z‖ ≤ 2 * M2 := fun z =>
    (norm_laplacian_le u z).trans (by linarith [h2 z])
  have c0 := hu.contDiff.continuous
  have c2 := Basic.continuous_laplacian hu.contDiff
  have bw : ∀ z, ‖θ * u z - Δ u z‖ ≤ θ * M0 + 2 * M2 := fun z =>
    (norm_sub_le _ _).trans (add_le_add (by
      rw [norm_mul, Real.norm_of_nonneg hθ.le]; gcongr; exact b0 z) (b2 z))
  obtain ⟨hi, he⟩ := integral_yukawa_mul hθ (w := fun z => θ * u z - Δ u z)
      ((continuous_const.mul c0).sub c2).aestronglyMeasurable
    (.of_forall bw)
  rw [he]
  let Q : ℝ → ℝ := fun t => -(Real.exp (-(θ * t)) * ∫ z, heat t z * u z)
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Q
      (Real.exp (-(θ * t)) * ∫ z, heat t z * (θ * u z - Δ u z)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(θ * t))) (Real.exp (-(θ * t)) * -θ) t := by
      simpa using ((hasDerivAt_id t).const_mul θ).neg.exp
    refine (h1.mul (hasDerivAt_integral_heat_mul ht hu)).neg.congr_deriv ?_
    have e : ∫ z, heat t z * (θ * u z - Δ u z) =
        θ * (∫ z, heat t z * u z) - ∫ z, heat t z * Δ u z := by
      rw [← integral_const_mul, ← integral_sub]
      · congr 1; ext z; ring
      · exact ((integrable_heat ht).mul_bdd c0.aestronglyMeasurable (.of_forall b0)).const_mul θ
      · exact (integrable_heat ht).mul_bdd c2.aestronglyMeasurable (.of_forall b2)
    rw [e]; ring
  have l0 : Tendsto Q (𝓝[>] 0) (𝓝 (-u 0)) := by
    have h1 := tendsto_integral_heat_mul c0 b0 0
    simp only [zero_sub, heat_neg] at h1
    have h2 : Tendsto (fun t : ℝ => Real.exp (-(θ * t))) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun t : ℝ => Real.exp (-(θ * t)) := by fun_prop
      have := this.tendsto 0
      simp only [mul_zero, neg_zero, Real.exp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 := (h2.mul h1).neg
    rw [one_mul] at h3
    exact h3
  have l1 : Tendsto Q atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => Real.exp (-(θ * t)) * M0) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hθ)).mul_const M0
      simpa using this
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [norm_neg, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    have h3 := norm_integral_le_of_norm_le ((integrable_heat ht).mul_const M0)
      (f := fun z => heat t z * u z) (.of_forall fun z => by
        rw [norm_mul, Real.norm_of_nonneg (heat_nonneg ht z)]
        exact mul_le_mul_of_nonneg_left (b0 z) (heat_nonneg ht z))
    rwa [integral_mul_const, integral_heat ht, one_mul] at h3
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (f := Function.update Q 0 (-u 0))
    (f' := fun t => Real.exp (-(θ * t)) * ∫ z, heat t z * (θ * u z - Δ u z)) ?_ ?_ hi ?_
  · rw [key]; simp
  · rw [continuousWithinAt_update_same]
    simpa using l0
  · intro t ht
    refine (hd t ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact Function.update_of_ne (ne_of_gt hs) _ _
  · refine l1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact (Function.update_of_ne (ne_of_gt hs) _ _).symm

end PlanarDrift.Kernels
