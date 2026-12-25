-- Adapted from an unpublished Lean project of S. Armstrong.
module

public import PlanarDrift.Proofs.Bg.Harnack.Circles

/-! A circle on which a function of `H¹` has a small oscillation, for the target `Bg.Harnack`
(`b.harnack.classical`, §9.2): the lemma of Lebesgue and Courant for a function which
satisfies the maximum principle and the minimum principle up to an error. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Gradient RealInnerProductSpace Real

namespace PlanarDrift.HarnackProof

/-- If the approximations have oscillation at most `L` on the circle of radius `ρ` infinitely often,
and `u` exceeds a bound on the circle by at most `T` inside, from above and from below, then the
essential oscillation of `u` in the disk is at most `L + 2 T`. -/
private theorem exists_Icc_of_circle {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH1 U u p)
    {x : Plane} {a : ℝ} (hxa : Metric.closedBall x a ⊆ U) {f : ℕ → Plane → ℝ}
    (hf : ∀ n, IsTest U (f n))
    (hfu : Tendsto (fun n => eLpNorm (fun y => f n y - u y) 2
      (volume.restrict (Metric.ball x a))) atTop (𝓝 0))
    (hfp : Tendsto (fun n => eLpNorm (fun y => ∇ (f n) y - p y) 2
      (volume.restrict (Metric.ball x a))) atTop (𝓝 0))
    (hae : ∀ᵐ y ∂volume.restrict (Metric.ball x a), Tendsto (fun n => f n y) atTop (𝓝 (u y)))
    {ρ L T : ℝ} (hρ : 0 < ρ) (hρa : ρ < a)
    (hmax : ∀ K, IsH10 U ((Metric.ball x ρ).indicator fun y => max (u y - K) 0)
      ((Metric.ball x ρ).indicator ({y | K < u y}.indicator p)) →
      ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), u y ≤ K + T)
    (hmin : ∀ K, IsH10 U ((Metric.ball x ρ).indicator fun y => max ((-u) y - K) 0)
      ((Metric.ball x ρ).indicator ({y | K < (-u) y}.indicator (-p))) →
      ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), (-u) y ≤ K + T)
    (hfreq : ∃ᶠ n in atTop, ∀ y ∈ Metric.sphere x ρ, ∀ y' ∈ Metric.sphere x ρ,
      |f n y - f n y'| ≤ L) :
    ∃ m M : ℝ, M - m ≤ L + 2 * T ∧ ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), u y ∈ Icc m M := by
  obtain ⟨φ, hφ, hφL⟩ := extraction_of_frequently_atTop hfreq
  have hφt := hφ.tendsto_atTop
  have hne : (Metric.sphere x ρ).Nonempty := NormedSpace.sphere_nonempty.mpr hρ.le
  have hcpt : IsCompact (Metric.sphere x ρ) := isCompact_sphere x ρ
  choose z hz hzmax using fun k => hcpt.exists_isMaxOn hne
    (hf (φ k)).contDiff.continuous.continuousOn
  choose z' hz' hzmin using fun k => hcpt.exists_isMinOn hne
    (hf (φ k)).contDiff.continuous.continuousOn
  set Mk : ℕ → ℝ := fun k => f (φ k) (z k) with hMk
  set mk : ℕ → ℝ := fun k => f (φ k) (z' k) with hmk
  have hosc : ∀ k, Mk k - mk k ≤ L := fun k =>
    (le_abs_self _).trans (hφL k _ (hz k) _ (hz' k))
  have hle : ∀ k, mk k ≤ Mk k := fun k => hzmax k (hz' k)
  have hAU : Metric.ball x a ⊆ U := Metric.ball_subset_closedBall.trans hxa
  have hum : AEMeasurable u (volume.restrict (Metric.ball x a)) :=
    (hu.memLp.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono hAU le_rfl)).aemeasurable
  -- the upper bound
  have hup : ∀ c : ℝ, (∃ᶠ k in atTop, Mk k < c) →
      ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), u y ≤ c + T := by
    intro c hc
    have key : ∀ j : ℕ, ∀ᵐ y ∂volume.restrict (Metric.ball x ρ),
        u y ≤ c + T + 1 / ((j : ℝ) + 1) := by
      intro j
      have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      obtain ⟨K, hK, hK0⟩ := exists_null_level hum (lt_add_of_pos_right c hj)
      have h := hmax K (isH10_cut_of_circle hU hb hu hxa (f := fun k => f (φ k))
        (fun k => hf (φ k)) (hfu.comp hφt) (hfp.comp hφt)
        (hae.mono fun y hy => hy.comp hφt) hρa hK0
        (hc.mono fun k hk y hy => (hzmax k hy).trans_lt (hk.trans hK.1)))
      exact h.mono fun y hy => by linarith [hK.2]
    filter_upwards [ae_all_iff.mpr key] with y hy
    refine ge_of_tendsto' (x := atTop) (f := fun j : ℕ => c + T + 1 / ((j : ℝ) + 1)) ?_ hy
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (c + T)
  -- the lower bound
  have hlow : ∀ c : ℝ, (∃ᶠ k in atTop, c < mk k) →
      ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), c - T ≤ u y := by
    intro c hc
    have key : ∀ j : ℕ, ∀ᵐ y ∂volume.restrict (Metric.ball x ρ),
        c - T - 1 / ((j : ℝ) + 1) ≤ u y := by
      intro j
      have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      obtain ⟨K, hK, hK0⟩ := exists_null_level hum.neg
        (lt_add_of_pos_right (-c) hj)
      have hntest : ∀ k, IsTest U (fun y => -f (φ k) y) := fun k =>
        ⟨(hf (φ k)).contDiff.neg, (hf (φ k)).compact.neg,
          (tsupport_neg (f (φ k))).le.trans (hf (φ k)).support⟩
      have hgrad : ∀ k y, ∇ (fun y => -f (φ k) y) y = -∇ (f (φ k)) y := by
        intro k y
        simp only [gradient, fderiv_fun_neg, map_neg]
      have h := hmin K (isH10_cut_of_circle hU hb (u := -u) (p := -p) hu.neg hxa
        (f := fun k y => -f (φ k) y) hntest
        ((hfu.comp hφt).congr fun k => by
          rw [Function.comp_apply, ← eLpNorm_neg]
          refine congrArg (eLpNorm · 2 _) (funext fun y => ?_)
          simp only [Pi.neg_apply]
          ring)
        ((hfp.comp hφt).congr fun k => by
          rw [Function.comp_apply, ← eLpNorm_neg]
          refine congrArg (eLpNorm · 2 _) (funext fun y => ?_)
          simp only [Pi.neg_apply, hgrad]
          abel)
        (hae.mono fun y hy => (hy.comp hφt).neg) hρa hK0
        (hc.mono fun k hk y hy => by
          have h1 : mk k ≤ f (φ k) y := hzmin k hy
          linarith [hK.1]))
      refine h.mono fun y hy => ?_
      simp only [Pi.neg_apply] at hy
      linarith [hK.2]
    filter_upwards [ae_all_iff.mpr key] with y hy
    refine le_of_tendsto' (x := atTop) (f := fun j : ℕ => c - T - 1 / ((j : ℝ) + 1)) ?_ hy
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (c - T)
  -- the boundary values are bounded
  have hμ : (ae (volume.restrict (Metric.ball x ρ))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    exact (Metric.measure_ball_pos volume x hρ).ne'
  have hbdd1 : ∃ N : ℕ, ∀ᶠ k in atTop, Mk k ≤ N + (L + T) := by
    by_contra h
    push Not at h
    have : ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), ∀ N : ℕ, (N : ℝ) ≤ u y :=
      ae_all_iff.mpr fun N => (hlow (N + T)
        ((h N).mono fun k hk => by linarith [hosc k])).mono fun y hy => by linarith
    obtain ⟨y, hy⟩ := this.exists
    obtain ⟨N, hN⟩ := exists_nat_gt (u y)
    exact absurd (hy N) (not_le.mpr hN)
  have hbdd2 : ∃ N : ℕ, ∀ᶠ k in atTop, -(N : ℝ) - (L + T) ≤ mk k := by
    by_contra h
    push Not at h
    have : ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), ∀ N : ℕ, u y ≤ -(N : ℝ) :=
      ae_all_iff.mpr fun N => (hup (-(N : ℝ) - T)
        ((h N).mono fun k hk => by linarith [hosc k])).mono fun y hy => by linarith
    obtain ⟨y, hy⟩ := this.exists
    obtain ⟨N, hN⟩ := exists_nat_gt (-u y)
    exact absurd (hy N) (not_le.mpr (by linarith))
  obtain ⟨N, hN⟩ := hbdd1
  obtain ⟨N', hN'⟩ := hbdd2
  have hmem : ∀ᶠ k in atTop, Mk k ∈ Icc (-(N' : ℝ) - (L + T)) (N + (L + T)) := by
    filter_upwards [hN, hN'] with k h1 h2
    exact ⟨h2.trans (hle k), h1⟩
  obtain ⟨b, -, χ, hχ, hlim⟩ := isCompact_Icc.tendsto_subseq' hmem.frequently
  have hfr : ∀ s : Set ℝ, s ∈ 𝓝 b → ∃ᶠ k in atTop, Mk k ∈ s := fun s hs =>
    hχ.tendsto_atTop.frequently (hlim.eventually_mem hs).frequently
  refine ⟨b - L - T, b + T, by linarith, ?_⟩
  have h1 : ∀ j : ℕ, ∀ᵐ y ∂volume.restrict (Metric.ball x ρ),
      u y ≤ b + T + 1 / ((j : ℝ) + 1) := fun j =>
    (hup _ (hfr _ (Iio_mem_nhds (lt_add_of_pos_right b
      (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity))))).mono fun y hy => by linarith
  have h2 : ∀ j : ℕ, ∀ᵐ y ∂volume.restrict (Metric.ball x ρ),
      b - L - T - 1 / ((j : ℝ) + 1) ≤ u y := by
    intro j
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    refine (hlow (b - L - 1 / ((j : ℝ) + 1))
      ((hfr _ (Ioi_mem_nhds (sub_lt_self b hj))).mono fun k hk => ?_)).mono fun y hy => by
        linarith
    have := hosc k
    have hk' : b - 1 / ((j : ℝ) + 1) < Mk k := hk
    linarith
  filter_upwards [ae_all_iff.mpr h1, ae_all_iff.mpr h2] with y hy1 hy2
  constructor
  · refine le_of_tendsto' (x := atTop) (f := fun j : ℕ => b - L - T - 1 / ((j : ℝ) + 1)) ?_ hy2
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (b - L - T)
  · refine ge_of_tendsto' (x := atTop) (f := fun j : ℕ => b + T + 1 / ((j : ℝ) + 1)) ?_ hy1
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (b + T)

/-- A function in `H¹` which exceeds its bounds on a circle by at most `T` inside the disk has the
essential oscillation `L + 2 T` in the disk of radius `s`, where `L²` is of the order of the
Dirichlet integral in the disk of radius `a`: the lemma of Lebesgue and Courant. -/
theorem exists_osc_of_circles {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH1 U u p)
    {x : Plane} {a s T E L : ℝ} (hxa : Metric.closedBall x a ⊆ U) (hs : 0 < s) (hsa : s < a)
    (hmax : ∀ ρ, s < ρ → ρ < a → ∀ K,
      IsH10 U ((Metric.ball x ρ).indicator fun y => max (u y - K) 0)
        ((Metric.ball x ρ).indicator ({y | K < u y}.indicator p)) →
      ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), u y ≤ K + T)
    (hmin : ∀ ρ, s < ρ → ρ < a → ∀ K,
      IsH10 U ((Metric.ball x ρ).indicator fun y => max ((-u) y - K) 0)
        ((Metric.ball x ρ).indicator ({y | K < (-u) y}.indicator (-p))) →
      ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), (-u) y ≤ K + T)
    (hE : ∫ y in Metric.ball x a, ‖p y‖ ^ 2 ≤ E) (hL : 0 ≤ L)
    (hLE : a * (2 * π * E) < L ^ 2 * (a - s)) :
    ∃ m M : ℝ, M - m ≤ L + 2 * T ∧ ∀ᵐ y ∂volume.restrict (Metric.ball x s), u y ∈ Icc m M := by
  have ha : 0 < a := hs.trans hsa
  have hAU : Metric.ball x a ⊆ U := Metric.ball_subset_closedBall.trans hxa
  set μ := volume.restrict (Metric.ball x a) with hμ
  have hμU : μ ≤ volume.restrict U := Measure.restrict_mono hAU le_rfl
  obtain ⟨f₀, hf₀, hfu₀, hfp₀⟩ := exists_approx hU hu hxa
  have hum : AEStronglyMeasurable u μ := hu.memLp.aestronglyMeasurable.mono_measure hμU
  have hpm : AEStronglyMeasurable p μ := hu.gradMemLp.aestronglyMeasurable.mono_measure hμU
  have htm : TendstoInMeasure μ f₀ atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hfu₀
  obtain ⟨σ, hσ, hae⟩ := htm.exists_seq_tendsto_ae
  set f : ℕ → Plane → ℝ := fun n => f₀ (σ n) with hfdef
  have hf : ∀ n, IsTest U (f n) := fun n => hf₀ (σ n)
  have hfu : Tendsto (fun n => eLpNorm (fun y => f n y - u y) 2 μ) atTop (𝓝 0) :=
    hfu₀.comp hσ.tendsto_atTop
  have hfp : Tendsto (fun n => eLpNorm (fun y => ∇ (f n) y - p y) 2 μ) atTop (𝓝 0) :=
    hfp₀.comp hσ.tendsto_atTop
  have hgc : ∀ n, Continuous (∇ (f n)) := fun n =>
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      ((hf n).contDiff.continuous_fderiv (by simp))
  -- the Dirichlet integrals on the circles
  set g : ℕ → Plane → ℝ≥0∞ := fun n y => ‖∇ (f n) y‖ₑ ^ 2 with hg
  have hgm : ∀ n, Measurable (g n) := fun n => (hgc n).enorm.measurable.pow_const 2
  set Φ : ℕ → ℝ → ℝ≥0∞ := fun n ρ => ENNReal.ofReal (2 * π) *
    ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * g n (x + ρ • angle θ) with hΦ
  have hcm : ∀ n, Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1 * g n (x + q.1 • angle q.2) :=
    fun n => measurable_fst.ennreal_ofReal.mul ((hgm n).comp (measurable_const.add
      (measurable_fst.smul (continuous_angle.measurable.comp measurable_snd))))
  have hΦm : ∀ n, Measurable (Φ n) := fun n =>
    (Measurable.lintegral_prod_right' (ν := volume.restrict (Ioo (-π) π)) (hcm n)).const_mul _
  set Φs : ℝ → ℝ≥0∞ := fun ρ => liminf (fun n => Φ n ρ) atTop with hΦs
  -- Fatou's lemma
  have hFatou : ∫⁻ ρ in Ioo 0 a, Φs ρ ≤ ENNReal.ofReal (2 * π) * eLpNorm p 2 μ ^ 2 := by
    refine (lintegral_liminf_le hΦm).trans ?_
    have hub : Tendsto (fun n => ENNReal.ofReal (2 * π) *
        (eLpNorm (fun y => ∇ (f n) y - p y) 2 μ + eLpNorm p 2 μ) ^ 2) atTop
        (𝓝 (ENNReal.ofReal (2 * π) * eLpNorm p 2 μ ^ 2)) := by
      have h1 := hfp.add (tendsto_const_nhds (x := eLpNorm p 2 μ))
      rw [zero_add] at h1
      exact ENNReal.Tendsto.const_mul ((ENNReal.continuous_pow 2).tendsto _ |>.comp h1)
        (Or.inr ENNReal.ofReal_ne_top)
    refine (liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans_eq hub.liminf_eq
    have hΦn : ∫⁻ ρ in Ioo 0 a, Φ n ρ ≤
        ENNReal.ofReal (2 * π) * ∫⁻ y, g n y ∂μ := by
      rw [hΦ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (lintegral_circles_le (hgm n) x a) _
    refine hΦn.trans (mul_le_mul_right ?_ _)
    rw [hg, ← Spaces.eLpNorm_two_sq (hgc n).aestronglyMeasurable]
    refine pow_le_pow_left₀ zero_le ?_ 2
    refine le_trans (le_of_eq (congrArg (eLpNorm · 2 μ) ?_))
      (eLpNorm_add_le (f := fun y => ∇ (f n) y - p y) (g := p) one_le_two)
    funext y
    rw [Pi.add_apply, sub_add_cancel]
  have hpfin : eLpNorm p 2 μ ≠ ∞ :=
    ((eLpNorm_mono_measure p hμU).trans_lt hu.gradMemLp).ne
  -- one circle with a small Dirichlet integral bounds the oscillation inside
  have hB : ∀ ρ L : ℝ, s < ρ → ρ < a → 0 ≤ L →
      ENNReal.ofReal ρ * Φs ρ < ENNReal.ofReal (L ^ 2) →
      ∃ m M : ℝ, M - m ≤ L + 2 * T ∧ ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), u y ∈ Icc m M := by
    intro ρ L hρs hρa hL h
    have hρ : 0 < ρ := hs.trans hρs
    have hρ0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.mpr hρ).ne'
    have h' : Φs ρ < ENNReal.ofReal (L ^ 2) / ENNReal.ofReal ρ := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hρ0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h
    refine exists_Icc_of_circle hU hb hu hxa hf hfu hfp hae hρ hρa
      (hmax ρ hρs hρa) (hmin ρ hρs hρa) ?_
    refine (frequently_lt_of_liminf_lt (h := h')).mono fun n hn y hy y' hy' => ?_
    have hn' : ENNReal.ofReal ρ * Φ n ρ < ENNReal.ofReal (L ^ 2) := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hρ0) (Or.inl ENNReal.ofReal_ne_top), mul_comm] at hn
      exact hn
    have hosc := abs_sub_le_of_mem_sphere ((hf n).contDiff.of_le (by exact_mod_cast le_top))
      hρ.le hy hy'
    have hm : Measurable fun θ => ENNReal.ofReal ρ * ‖∇ (f n) (x + ρ • angle θ)‖ₑ :=
      (((hgc n).comp (continuous_const.add (continuous_angle.const_smul ρ))).enorm.measurable
        ).const_mul _
    have hCS := sq_lintegral_angle_le hm.aemeasurable
    have e : ENNReal.ofReal (2 * π) *
        ∫⁻ θ in Ioo (-π) π, (ENNReal.ofReal ρ * ‖∇ (f n) (x + ρ • angle θ)‖ₑ) ^ 2 =
        ENNReal.ofReal ρ * Φ n ρ := by
      have e1 : ∀ θ, (ENNReal.ofReal ρ * ‖∇ (f n) (x + ρ • angle θ)‖ₑ) ^ 2 =
          ENNReal.ofReal ρ * (ENNReal.ofReal ρ * g n (x + ρ • angle θ)) := fun θ => by
        simp only [hg]
        ring
      simp only [e1, hΦ]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ring
    have hlt : (ENNReal.ofReal |f n y - f n y'|) ^ 2 < ENNReal.ofReal L ^ 2 := by
      rw [← ENNReal.ofReal_pow hL]
      exact ((pow_le_pow_left₀ zero_le hosc 2).trans (hCS.trans_eq e)).trans_lt hn'
    have : ENNReal.ofReal |f n y - f n y'| < ENNReal.ofReal L := by
      by_contra h
      exact absurd (pow_le_pow_left₀ zero_le (not_lt.mp h) 2) (not_le.mpr hlt)
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mp this).le
  have hp2 : eLpNorm p 2 μ ^ 2 = ENNReal.ofReal (∫ y, ‖p y‖ ^ 2 ∂μ) :=
    sq_eLpNorm_two_eq_ofReal hpfin.lt_top
  -- a good circle
  obtain ⟨ρ, hρ, hlt⟩ : ∃ ρ ∈ Ioo s a, ENNReal.ofReal ρ * Φs ρ < ENNReal.ofReal (L ^ 2) := by
    by_contra h
    push Not at h
    have h1 : ∀ ρ ∈ Ioo s a, ENNReal.ofReal (L ^ 2 / a) ≤ Φs ρ := by
      intro ρ hρ
      rw [ENNReal.ofReal_div_of_pos ha]
      refine ENNReal.div_le_of_le_mul' ((h ρ hρ).trans ?_)
      gcongr
      exact hρ.2.le
    have h2 : ENNReal.ofReal (L ^ 2 / a * (a - s)) ≤ ENNReal.ofReal (2 * π * E) := by
      rw [ENNReal.ofReal_mul (by positivity), ← Real.volume_Ioo, ← setLIntegral_const]
      refine (setLIntegral_mono' measurableSet_Ioo h1).trans
        ((lintegral_mono_set (Ioo_subset_Ioo_left hs.le)).trans (hFatou.trans ?_))
      rw [hp2, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hE (by positivity))
    have hE0 : 0 ≤ E := (integral_nonneg fun y => sq_nonneg _).trans hE
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity), div_mul_eq_mul_div, div_le_iff₀ ha] at h2
    linarith
  obtain ⟨m, M, hmM, h⟩ := hB ρ L hρ.1 hρ.2 hL hlt
  exact ⟨m, M, hmM, ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hρ.1.le) h⟩

end PlanarDrift.HarnackProof
