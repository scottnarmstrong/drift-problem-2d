module

public import PlanarDrift.Proofs.Bg.Lipschitz.Hardy
public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Bg.SpacesNew.Increment

/-! The integral of a function over a thin set `K`, for the target `Bg.LipH1Layer` (§8.2). If
the lines in the direction `e` meet `K` in sets of length at most `a`, then `∫_K φ²` is at most
`a` times the norm of `φ` in `H¹` of the set `W` which `K` sweeps in a translation of length `ℓ`.
First for smooth functions, by averaging the fundamental theorem of calculus over the length of the
translation, then for `H¹(U)`. -/

public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal

namespace PlanarDrift.Lip

/-- The integral over all translates of `K`, by Tonelli's theorem. -/
private theorem lintegral_column_le {K W : Set Plane} (hK : MeasurableSet K)
    (hW : MeasurableSet W) {e : Plane} {ℓ a : ℝ}
    (hKW : ∀ x ∈ K, ∀ τ ∈ Icc 0 ℓ, x + τ • e ∈ W)
    (hth : ∀ y, volume {τ : ℝ | y - τ • e ∈ K} ≤ ENNReal.ofReal a) {F : Plane → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ τ in Ioc 0 ℓ, ∫⁻ x in K, F (x + τ • e) ≤ ENNReal.ofReal a * ∫⁻ y in W, F y := by
  have hm : Measurable fun q : ℝ × Plane => K.indicator 1 (q.2 - q.1 • e) * F q.2 :=
    ((measurable_one.indicator hK).comp (by fun_prop)).mul (hF.comp measurable_snd)
  calc ∫⁻ τ in Ioc 0 ℓ, ∫⁻ x in K, F (x + τ • e)
      = ∫⁻ τ in Ioc 0 ℓ, ∫⁻ y, K.indicator 1 (y - τ • e) * F y := by
        refine lintegral_congr fun τ => ?_
        rw [← lintegral_sub_right_eq_self (μ := volume)
          (fun y => K.indicator 1 (y - τ • e) * F y) (-(τ • e)), ← lintegral_indicator hK]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ K <;> simp [hx]
    _ = ∫⁻ y, ∫⁻ τ in Ioc 0 ℓ, K.indicator 1 (y - τ • e) * F y :=
        lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ y, W.indicator (fun y => ENNReal.ofReal a * F y) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ W
        · rw [indicator_of_mem hy]
          have hs : MeasurableSet {τ : ℝ | y - τ • e ∈ K} :=
            hK.preimage (by fun_prop : Measurable fun τ : ℝ => y - τ • e)
          have hKm : Measurable fun τ : ℝ => K.indicator (1 : Plane → ℝ≥0∞) (y - τ • e) :=
            (measurable_one.indicator hK).comp (by fun_prop)
          rw [lintegral_mul_const _ hKm]
          gcongr
          calc _ ≤ ∫⁻ τ : ℝ, {τ : ℝ | y - τ • e ∈ K}.indicator 1 τ :=
                setLIntegral_le_lintegral _ _
            _ = volume {τ : ℝ | y - τ • e ∈ K} := lintegral_indicator_one hs
            _ ≤ _ := hth y
        · rw [indicator_of_notMem hy, nonpos_iff_eq_zero]
          refine setLIntegral_eq_zero measurableSet_Ioc fun τ hτ => ?_
          have : y - τ • e ∉ K := fun h => hy (by
            simpa using hKW _ h τ (Ioc_subset_Icc_self hτ))
          simp [this]
    _ = _ := by rw [lintegral_indicator hW, lintegral_const_mul _ hF]

private theorem sq_le_column {φ : Plane → ℝ} (hφ : IsTest univ φ) {e : Plane} (he : ‖e‖ = 1)
    {ℓ τ : ℝ} (hτ : τ ∈ Ioc 0 ℓ) (x : Plane) :
    φ x ^ 2 ≤ 2 * φ (x + τ • e) ^ 2 + 2 * ℓ * ∫ s in Ioc 0 ℓ, ‖∇ φ (x + s • e)‖ ^ 2 := by
  have hℓ : 0 < ℓ := hτ.1.trans_le hτ.2
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => φ (x + s • e)) (fderiv ℝ φ (x + s • e) e) s :=
    fun s => (hφ.differentiable (x + s • e)).hasFDerivAt.comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const e).const_add x)
  have hc : Continuous fun s : ℝ => fderiv ℝ φ (x + s • e) e :=
    (hφ.continuous_fderiv_apply e).comp (by fun_prop)
  have hg : Continuous fun s : ℝ => ‖∇ φ (x + s • e)‖ :=
    (hφ.continuous_gradient.comp (by fun_prop)).norm
  have h1 : ∫ s in (0 : ℝ)..τ, fderiv ℝ φ (x + s • e) e = φ (x + τ • e) - φ x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hc.intervalIntegrable _ _)]
    simp
  rw [intervalIntegral.integral_of_le hτ.1.le] at h1
  have hi : IntegrableOn (fun s : ℝ => ‖∇ φ (x + s • e)‖) (Ioc 0 ℓ) :=
    hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : |φ (x + τ • e) - φ x| ≤ ∫ s in Ioc 0 ℓ, ‖∇ φ (x + s • e)‖ := by
    rw [← h1, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on (hc.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hi.mono_set (Ioc_subset_Ioc_right hτ.2)) measurableSet_Ioc fun s _ => ?_).trans
      (setIntegral_mono_set hi (ae_of_all _ fun _ => norm_nonneg _)
        (Ioc_subset_Ioc_right hτ.2).eventuallyLE)
    have e1 : fderiv ℝ φ (x + s • e) e = ⟪∇ φ (x + s • e), e⟫ := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [e1]
    simpa [he] using norm_inner_le_norm (𝕜 := ℝ) (∇ φ (x + s • e)) e
  have m1 : MemLp (fun s : ℝ => ‖∇ φ (x + s • e)‖) 2 (volume.restrict (Ioc 0 ℓ)) :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2
      ((hg.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have h3 := abs_integral_inner_le m1 (memLp_const (1 : ℝ))
  simp only [RCLike.inner_apply, conj_trivial, one_mul, norm_norm, norm_one, one_pow,
    integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hℓ.le, sub_zero,
    smul_eq_mul, mul_one] at h3
  have hG : 0 ≤ ∫ s in Ioc 0 ℓ, ‖∇ φ (x + s • e)‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h4 := pow_le_pow_left₀ (abs_nonneg _) (h2.trans ((le_abs_self _).trans h3)) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hG, Real.sq_sqrt hℓ.le] at h4
  nlinarith [sq_nonneg (2 * φ (x + τ • e) - φ x)]

/-- The bound for smooth functions. -/
theorem isTest_column_le {φ : Plane → ℝ} (hφ : IsTest univ φ) {K W : Set Plane}
    (hK : MeasurableSet K) (hW : MeasurableSet W) {e : Plane} (he : ‖e‖ = 1) {ℓ a : ℝ}
    (hℓ : 0 < ℓ) (ha : 0 ≤ a) (hKW : ∀ x ∈ K, ∀ τ ∈ Icc 0 ℓ, x + τ • e ∈ W)
    (hth : ∀ y, volume {τ : ℝ | y - τ • e ∈ K} ≤ ENNReal.ofReal a) :
    ∫ x in K, φ x ^ 2 ≤
      a * (2 / ℓ * (∫ x in W, φ x ^ 2) + 2 * ℓ * ∫ x in W, ‖∇ φ x‖ ^ 2) := by
  have hφc := hφ.continuous
  have hgc := hφ.continuous_gradient
  have i1 : Integrable (fun x => φ x ^ 2) volume := (hφ.memLp 2 volume).integrable_sq
  have i2 : Integrable (fun x => ‖∇ φ x‖ ^ 2) volume :=
    (hφ.memLp_gradient 2 volume).integrable_norm_pow two_ne_zero
  have m1 : Measurable fun x => ENNReal.ofReal (φ x ^ 2) := by fun_prop
  have m2 : Measurable fun x => ENNReal.ofReal (‖∇ φ x‖ ^ 2) :=
    ((hgc.norm.pow 2).measurable).ennreal_ofReal
  have b1 := lintegral_column_le hK hW hKW hth m1
  have b2 := lintegral_column_le hK hW hKW hth m2
  have hpt : ∀ x, ∀ τ ∈ Ioc 0 ℓ, ENNReal.ofReal (φ x ^ 2) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (φ (x + τ • e) ^ 2) + ENNReal.ofReal (2 * ℓ) *
        ∫⁻ s in Ioc 0 ℓ, ENNReal.ofReal (‖∇ φ (x + s • e)‖ ^ 2) := fun x τ hτ => by
    have hi : IntegrableOn (fun s : ℝ => ‖∇ φ (x + s • e)‖ ^ 2) (Ioc 0 ℓ) :=
      ((hgc.comp (by fun_prop : Continuous fun s : ℝ => x + s • e)).norm.pow
        2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (sq_le_column hφ he hτ x)
  have hjm : Measurable fun q : Plane × ℝ => ENNReal.ofReal (‖∇ φ (q.1 + q.2 • e)‖ ^ 2) :=
    m2.comp (by fun_prop : Measurable fun q : Plane × ℝ => q.1 + q.2 • e)
  have hjm1 : Measurable fun q : ℝ × Plane => ENNReal.ofReal (φ (q.2 + q.1 • e) ^ 2) :=
    m1.comp (by fun_prop : Measurable fun q : ℝ × Plane => q.2 + q.1 • e)
  set Φ := ∫⁻ x in K, ENNReal.ofReal (φ x ^ 2) with hΦ
  have hsw : ∫⁻ x in K, ∫⁻ s in Ioc 0 ℓ, ENNReal.ofReal (‖∇ φ (x + s • e)‖ ^ 2) =
      ∫⁻ s in Ioc 0 ℓ, ∫⁻ x in K, ENNReal.ofReal (‖∇ φ (x + s • e)‖ ^ 2) :=
    lintegral_lintegral_swap hjm.aemeasurable
  have hvol : volume (Ioc 0 ℓ) = ENNReal.ofReal ℓ := by simp
  have hmain : Φ * ENNReal.ofReal ℓ ≤
      ENNReal.ofReal 2 * (ENNReal.ofReal a * ∫⁻ y in W, ENNReal.ofReal (φ y ^ 2)) +
        ENNReal.ofReal (2 * ℓ) * (ENNReal.ofReal a * ∫⁻ y in W, ENNReal.ofReal (‖∇ φ y‖ ^ 2))
            * ENNReal.ofReal ℓ := by
    calc Φ * ENNReal.ofReal ℓ = ∫⁻ _ in Ioc 0 ℓ, Φ := by rw [setLIntegral_const, hvol]
      _ ≤ ∫⁻ τ in Ioc 0 ℓ, (ENNReal.ofReal 2 * (∫⁻ x in K,
          ENNReal.ofReal (φ (x + τ • e) ^ 2)) + ENNReal.ofReal (2 * ℓ) *
            ∫⁻ x in K, ∫⁻ s in Ioc 0 ℓ, ENNReal.ofReal (‖∇ φ (x + s • e)‖ ^ 2)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_
          have m3 : Measurable fun x => ENNReal.ofReal (φ (x + τ • e) ^ 2) :=
            m1.comp (by fun_prop : Measurable fun x : Plane => x + τ • e)
          rw [← lintegral_const_mul _ m3, ← lintegral_const_mul _ hjm.lintegral_prod_right',
            ← lintegral_add_left (m3.const_mul _)]
          exact lintegral_mono fun x => hpt x τ hτ
      _ = ENNReal.ofReal 2 * (∫⁻ τ in Ioc 0 ℓ, ∫⁻ x in K, ENNReal.ofReal (φ (x + τ • e) ^ 2)) +
          ENNReal.ofReal (2 * ℓ) * (∫⁻ s in Ioc 0 ℓ, ∫⁻ x in K,
            ENNReal.ofReal (‖∇ φ (x + s • e)‖ ^ 2)) * ENNReal.ofReal ℓ := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol,
            lintegral_const_mul _ hjm1.lintegral_prod_right', hsw]
      _ ≤ _ := by gcongr
  rw [hΦ, ← ofReal_integral_eq_lintegral_ofReal i1.integrableOn (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal i1.integrableOn (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal i2.integrableOn (ae_of_all _ fun _ => sq_nonneg _)]
    at hmain
  have n0 : 0 ≤ ∫ x in K, φ x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have n1 : 0 ≤ ∫ x in W, φ x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have n2 : 0 ≤ ∫ x in W, ‖∇ φ x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  generalize ∫ x in K, φ x ^ 2 = X at *
  generalize ∫ x in W, φ x ^ 2 = Y at *
  generalize ∫ x in W, ‖∇ φ x‖ ^ 2 = Z at *
  rw [← ENNReal.ofReal_mul n0, ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain
  rw [← mul_le_mul_iff_of_pos_right hℓ]
  refine hmain.trans_eq ?_
  field_simp

/-- The bound for functions in `H¹(U)`, if `W` is a compact subset of `U`. -/
theorem isH1_column_le {U : Set Plane} (hU : IsOpen U) {g : Plane → ℝ}
    {p : Plane → Plane} (h : IsH1 U g p) {K W : Set Plane} (hK : MeasurableSet K)
    (hW : IsCompact W) (hWU : W ⊆ U) {e : Plane} (he : ‖e‖ = 1) {ℓ a : ℝ} (hℓ : 0 < ℓ)
    (ha : 0 ≤ a) (hKW : ∀ x ∈ K, ∀ τ ∈ Icc 0 ℓ, x + τ • e ∈ W)
    (hth : ∀ y, volume {τ : ℝ | y - τ • e ∈ K} ≤ ENNReal.ofReal a) :
    ∫ x in K, g x ^ 2 ≤
      a * (2 / ℓ * (∫ x in W, g x ^ 2) + 2 * ℓ * ∫ x in W, ‖p x‖ ^ 2) := by
  have hWm := hW.measurableSet
  have hKW' : K ⊆ W := fun x hx => by simpa using hKW x hx 0 ⟨le_rfl, hℓ.le⟩
  obtain ⟨θ, hθ, hθ1⟩ := Spaces.exists_isTest_one_nhds hW hU hWU
  obtain ⟨φ, hφ, h1, h2⟩ := (h.mul_cutoff hU hθ).approx
  have hg1 : ∀ x ∈ W, θ x * g x = g x := fun x hx => by rw [(hθ1 x hx).eq_of_nhds, one_mul]
  have hg2 : ∀ x ∈ W, θ x • p x + g x • ∇ θ x = p x := fun x hx => by
    have : ∇ θ x = 0 := by rw [gradient, (hθ1 x hx).fderiv_eq]; simp
    rw [this, (hθ1 x hx).eq_of_nhds]
    simp
  have key : ∀ S : Set Plane, MeasurableSet S → S ⊆ W →
      Tendsto (fun n => ∫ x in S, φ n x ^ 2) atTop (𝓝 (∫ x in S, g x ^ 2)) := fun S hS hSW => by
    have := Spaces.tendsto_integral_norm_sq (μ := volume.restrict S) (fun n => (hφ n).memLp 2 _)
      (h.memLp.mono_measure (Measure.restrict_mono_set _ (hSW.trans hWU))) ?_
    · simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    refine (eLpNorm_congr_ae ?_).trans_le
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (hSW.trans hWU)))
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [hg1 x (hSW hx)]
  have key2 : Tendsto (fun n => ∫ x in W, ‖∇ (φ n) x‖ ^ 2) atTop (𝓝 (∫ x in W, ‖p x‖ ^ 2)) := by
    refine Spaces.tendsto_integral_norm_sq (fun n => (hφ n).memLp_gradient 2 _)
      (h.gradMemLp.mono_measure (Measure.restrict_mono_set _ hWU)) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => ?_
    refine (eLpNorm_congr_ae ?_).trans_le
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hWU))
    filter_upwards [ae_restrict_mem hWm] with x hx
    rw [hg2 x hx]
  exact le_of_tendsto_of_tendsto' (key K hK hKW')
    ((((key W hWm le_rfl).const_mul _).add (key2.const_mul _)).const_mul a) fun n =>
    isTest_column_le ((hφ n).mono (subset_univ _)) hK hWm he hℓ ha hKW hth

end PlanarDrift.Lip
