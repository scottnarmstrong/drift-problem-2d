module

public import PlanarDrift.Proofs.Bg.SpacesNew.Shift
public import PlanarDrift.Proofs.Density.Suprema.Exists
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Model.SetupSuprema
public import PlanarDrift.Statements.Model.Continuity

/-! `u.s910.meas`, the general fact (§1.8, §9.2, §9.3, §10.3): suprema over positive solutions
are finite, measurable and local. `Density.SupMeasurable.Stmt` from `Model.PositiveCompact`, and
from `Killed.Data` and `Good.Comparison` for the existence of positive solutions. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace DensitySup

/-! ### Converging drifts and converging shifts -/

private theorem one_le_weight {R : ℝ} {x : Plane} (hx : x ∈ ball (0 : Plane) R) :
    1 ≤ ENNReal.ofReal ((1 + R) ^ (3 : ℝ)) * ENNReal.ofReal ((1 + ‖x‖) ^ (-3 : ℝ)) := by
  rw [mem_ball_zero_iff] at hx
  have h0 : 0 < 1 + ‖x‖ := by positivity
  have hR : 0 ≤ R := (norm_nonneg x).trans hx.le
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
  exact Real.rpow_le_rpow h0.le (by linarith) (by norm_num)

private theorem lintegral_ball_le {f : Plane → ℝ≥0∞} (hf : Measurable f) (R : ℝ) :
    ∫⁻ x in ball (0 : Plane) R, f x ≤
      ENNReal.ofReal ((1 + R) ^ (3 : ℝ)) * ∫⁻ x, f x ∂driftWeight := by
  have hm : Measurable fun x : Plane => ENNReal.ofReal ((1 + ‖x‖) ^ (-3 : ℝ)) := by fun_prop
  rw [driftWeight, lintegral_withDensity_eq_lintegral_mul _ hm hf,
    ← lintegral_const_mul _ (hm.mul hf)]
  refine (setLIntegral_mono (by fun_prop) fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
  rw [Pi.mul_apply, ← mul_assoc]
  exact le_mul_of_one_le_left (zero_le) (one_le_weight hx)

private theorem tendsto_lintegral_ball {bs : ℕ → Drift} {b : Drift}
    (h : Tendsto bs atTop (𝓝 b)) (R : ℝ) :
    Tendsto (fun n => ∫⁻ x in ball (0 : Plane) R, ‖bs n x - b x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (bs n).toLp) atTop (𝓝 b.toLp) :=
    (Drift.isometry_toLp.continuous.tendsto b).comp h
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h1
  have h4 (c : Drift) : (c : Plane → Plane) =ᵐ[driftWeight] c.toLp := by
    have := c.value_ae_eq
    rwa [EventuallyEq, ← ae_driftWeight] at this
  have h5 (n : ℕ) : eLpNorm (⇑(bs n).toLp - ⇑b.toLp) 2 driftWeight ^ (2 : ℝ) =
      ∫⁻ x, ‖bs n x - b x‖ₑ ^ (2 : ℝ) ∂driftWeight := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)), ENNReal.toReal_ofNat,
      ← ENNReal.rpow_mul]
    norm_num
    refine lintegral_congr_ae ?_
    filter_upwards [h4 (bs n), h4 b] with x hx hx'
    simp only [← hx, ← hx']
  have h6 := h1.ennrpow_const (2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h6
  simp only [h5] at h6
  have h7 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((1 + R) ^ (3 : ℝ))) h6
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h7
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 (fun _ => zero_le)
    fun n => lintegral_ball_le
      ((((bs n).measurable_coe.sub b.measurable_coe).enorm).pow_const _) R

/-- For drifts and shifts which converge, a subsequence of the shifted drifts converges almost
everywhere in a bounded set. -/
theorem exists_subseq_ae {bs : ℕ → Drift} {b : Drift} (h : Tendsto bs atTop (𝓝 b))
    {ys : ℕ → Plane} {y : Plane} (hy : Tendsto ys atTop (𝓝 y)) {V : Set Plane}
    (hVm : MeasurableSet V) (hV : Bornology.IsBounded V) : ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂volume.restrict V,
        Tendsto (fun n => bs (k n) (x + ys (k n))) atTop (𝓝 (b (x + y))) := by
  obtain ⟨R₀, hR₀, hVR⟩ := hV.subset_ball_lt 0 0
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto ys hy).exists_norm_le
  have hMn : ∀ n, ‖ys n‖ ≤ M := fun n => hM _ (mem_range_self n)
  have hMy : ‖y‖ ≤ M := le_of_tendsto' hy.norm hMn
  have hfin : IsFiniteMeasure (volume.restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hV.measure_lt_top⟩
  set R := R₀ + M with hR
  have hin : ∀ x ∈ V, ∀ t : Plane, ‖t‖ ≤ M → x + t ∈ ball (0 : Plane) R := fun x hx t ht => by
    have := mem_ball_zero_iff.1 (hVR hx)
    rw [mem_ball_zero_iff]
    linarith [norm_add_le x t]
  -- the drifts at the same shift
  have hA : Tendsto (fun n => eLpNorm (fun x => bs n (x + ys n) - b (x + ys n)) 2
      (volume.restrict V)) atTop (𝓝 0) := by
    have h1 := (tendsto_lintegral_ball h R).ennrpow_const (1 / 2 : ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    have hm : Measurable fun x => bs n x - b x := (bs n).measurable_coe.sub b.measurable_coe
    have hm2 : Measurable fun x => bs n (x + ys n) - b (x + ys n) :=
      hm.comp (measurable_add_const (ys n))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hm2.aestronglyMeasurable, ENNReal.toReal_ofNat]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have hG : Measurable ((ball (0 : Plane) R).indicator fun x => ‖bs n x - b x‖ₑ ^ (2 : ℝ)) :=
      (hm.enorm.pow_const _).indicator measurableSet_ball
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_add_right_eq_self
      ((ball (0 : Plane) R).indicator fun x => ‖bs n x - b x‖ₑ ^ (2 : ℝ)) (ys n)]
    refine (setLIntegral_mono (hG.comp (measurable_add_const (ys n))) fun x hx => ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [Function.comp_apply, indicator_of_mem (hin x hx _ (hMn n))]
  -- the limit drift at converging shifts
  have hB : Tendsto (fun n => eLpNorm (fun x => b (x + ys n) - b (x + y)) 2
      (volume.restrict V)) atTop (𝓝 0) := by
    set F : Plane → Plane := fun x => (ball (0 : Plane) R).indicator b (x + y) with hF
    have hFm : MemLp F 2 volume := by
      have h1 : MemLp ((ball (0 : Plane) R).indicator b) 2 volume := by
        rw [memLp_indicator_iff_restrict measurableSet_ball]
        have : IsFiniteMeasure (volume.restrict (ball (0 : Plane) R)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
        exact MemLp.of_bound b.measurable_coe.aestronglyMeasurable 1
          (ae_of_all _ b.norm_value_le)
      exact h1.comp_measurePreserving (measurePreserving_add_right volume y)
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hs⟩ := Spaces.exists_eLpNorm_shift_sub_le hFm (S := ball 0 R₀)
      measurableSet_ball isBounded_ball 0 hε.ne'
    filter_upwards [Metric.tendsto_nhds.1 hy δ hδ] with n hn
    refine le_trans ?_ (hs 1 (y - ys n) (by simpa using hδ) (by rwa [← dist_eq_norm, dist_comm]))
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (eLpNorm_mono_measure _ (Measure.restrict_mono hVR le_rfl))
    filter_upwards [ae_restrict_mem hVm] with x hx
    simp only [hF, zero_add, sub_zero, one_smul]
    rw [show x - (y - ys n) + y = x + ys n by abel, indicator_of_mem (hin x hx _ (hMn n)),
      indicator_of_mem (hin x hx _ hMy)]
  have hC : Tendsto (fun n => eLpNorm ((fun x => bs n (x + ys n)) - fun x => b (x + y)) 2
      (volume.restrict V)) atTop (𝓝 0) := by
    have h1 := hA.add hB
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    refine le_trans (le_of_eq (congrArg (eLpNorm · 2 _) ?_)) (eLpNorm_add_le one_le_two)
    funext x
    simp
  obtain ⟨k, hk, hlim⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hC).exists_seq_tendsto_ae
  exact ⟨k, hk, hlim⟩

/-! ### The supremum -/

/-- Positive solutions, or those with zero flux, which are one at the point `x₀`: compactness, with
a converging parameter in the functional. -/
theorem exists_limit (hP : Model.PositiveCompact.Stmt) {τ : Type*} [TopologicalSpace τ] {η : ℝ}
    {V : Set Plane} {Φ : τ → (Plane → ℝ) → ℝ} (hη : 0 ≤ η) (hV : IsOpen V)
    (hc : IsPreconnected V)
    (hΦ : ∀ (v : ℕ → τ) (v₀ : τ) (w : ℕ → Plane → ℝ) (w₀ : Plane → ℝ), Tendsto v atTop (𝓝 v₀) →
      (∀ n, ContinuousOn (w n) V ∧ ∀ x ∈ V, 0 < w n x) → ContinuousOn w₀ V →
      (∀ x ∈ V, 0 < w₀ x) → TendstoLocallyUniformlyOn w w₀ atTop V →
      Tendsto (fun n => Φ (v n) (w n)) atTop (𝓝 (Φ v₀ w₀)))
    {sols : (Plane → Plane) → Set Plane → Set (Plane → ℝ)}
    (hs : sols = posSols η ∨ sols = fluxSols η) {x₀ : Plane} (hx₀ : x₀ ∈ V)
    {βs : ℕ → Plane → Plane} {β : Plane → Plane} (hβs : ∀ n, Measurable (βs n) ∧ ∀ x, ‖βs n x‖ ≤ 1)
    (hβ : Measurable β) (hβ1 : ∀ x, ‖β x‖ ≤ 1)
    (hlim : ∀ᵐ x ∂volume.restrict V, Tendsto (fun n => βs n x) atTop (𝓝 (β x)))
    {v : ℕ → τ} {v₀ : τ} (hv : Tendsto v atTop (𝓝 v₀)) {w : ℕ → Plane → ℝ}
    (hw : ∀ n, w n ∈ sols (βs n) V ∧ w n x₀ = 1) :
    ∃ w₀ ∈ sols β V, w₀ x₀ = 1 ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => Φ (v (k n)) (w (k n))) atTop (𝓝 (Φ v₀ w₀)) := by
  have hsub : ∀ b, sols b V ⊆ posSols η b V := by
    rcases hs with rfl | rfl
    · exact fun b => Subset.rfl
    · exact fun b => fluxSols_subset η b V
  obtain ⟨w₀, hw₀, h1, k, hk, hu⟩ := hP η V x₀ hη hV hc hx₀ βs β hβs hβ hβ1 hlim
    (fun b => sols b V) (by rcases hs with rfl | rfl <;> simp) w hw
  have hp : ∀ {b w}, w ∈ sols b V → ContinuousOn w V ∧ ∀ x ∈ V, 0 < w x := fun h => by
    obtain ⟨⟨p, hp⟩, hpos⟩ := hsub _ h
    exact ⟨hp.continuousOn, hpos⟩
  exact ⟨w₀, hw₀, h1, k, hk, hΦ _ v₀ _ w₀ (hv.comp hk.tendsto_atTop) (fun n => hp (hw (k n)).1)
    (hp hw₀).1 (hp hw₀).2 hu⟩

theorem image_normalized {τ : Type*} {η : ℝ} {V : Set Plane} {Φ : τ → (Plane → ℝ) → ℝ}
    (hΦ : ∀ (v : τ) (w : Plane → ℝ) (c : ℝ), ContinuousOn w V → (∀ x ∈ V, 0 < w x) → 0 < c →
      Φ v (fun x => c * w x) = Φ v w)
    {sols : (Plane → Plane) → Set Plane → Set (Plane → ℝ)}
    (hs : sols = posSols η ∨ sols = fluxSols η) {x₀ : Plane} (hx₀ : x₀ ∈ V) (b : Plane → Plane)
    (v : τ) : Φ v '' {w ∈ sols b V | w x₀ = 1} = Φ v '' sols b V := by
  refine Subset.antisymm (image_mono fun w hw => hw.1) ?_
  rintro _ ⟨w, hw, rfl⟩
  have h1 : w ∈ posSols η b V := by
    rcases hs with rfl | rfl
    · exact hw
    · exact fluxSols_subset η b V hw
  have h0 : 0 < w x₀ := h1.2 x₀ hx₀
  refine ⟨fun x => (w x₀)⁻¹ * w x, ⟨?_, inv_mul_cancel₀ h0.ne'⟩, ?_⟩
  · rcases hs with rfl | rfl
    · exact posSols_const_mul hw (inv_pos.2 h0)
    · exact fluxSols_const_mul hw (inv_pos.2 h0)
  · obtain ⟨⟨p, hp⟩, hpos⟩ := h1
    exact hΦ v w _ hp.continuousOn hpos (inv_pos.2 h0)

end DensitySup

open DensitySup in
/-- `u.s910.meas`, the general fact. -/
theorem Density.SupMeasurable.proof_of (hP : Model.PositiveCompact.Stmt)
    (hD : Killed.Data.Stmt) : Density.SupMeasurable.Stmt := by
  intro τ _ _ _ _ η V Φ hη hV hc hVb hhom hcont sols hs
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  have hne : ∀ b : Plane → Plane, Measurable b → (∀ x, ‖b x‖ ≤ 1) → (sols b V).Nonempty := by
    intro b hbm hb
    have h := exists_fluxSols hD Good.Comparison.proof hη hbm hb hVb
    rcases hs with rfl | rfl
    · exact h.mono (fluxSols_subset η b V)
    · exact h
  have hbd : ∀ b : Plane → Plane, Measurable b → (∀ x, ‖b x‖ ≤ 1) → ∀ v,
      BddAbove (Φ v '' sols b V) := by
    intro b hbm hb v
    rw [← image_normalized hhom hs hx₀]
    by_contra hn
    rw [not_bddAbove_iff] at hn
    choose t ht hlt using fun n : ℕ => hn n
    choose w hw hwt using ht
    obtain ⟨w₀, -, -, k, hk, hlim⟩ := exists_limit hP hη hV hc.isPreconnected hcont hs hx₀
      (βs := fun _ => b) (β := b) (fun _ => ⟨hbm, hb⟩) hbm hb (ae_of_all _ fun _ =>
      tendsto_const_nhds) (v := fun _ => v) tendsto_const_nhds (w := w) hw
    refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono (fun n => ?_)
      (tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop)) _ hlim
    rw [hwt]
    exact (hlt (k n)).le
  have hm : Measurable fun q : (τ × Plane) × Drift =>
      sSup (Φ q.1.1 '' sols (fun x => q.2 (x + q.1.2)) V) := by
    have hb : ∀ q : (τ × Plane) × Drift, Measurable (fun x => q.2 (x + q.1.2)) ∧
        ∀ x, ‖q.2 (x + q.1.2)‖ ≤ 1 := fun q =>
      ⟨q.2.measurable_coe.comp (measurable_add_const _), fun x => q.2.norm_value_le _⟩
    refine UpperSemicontinuous.measurable ?_
    simp only [← image_normalized hhom hs hx₀]
    refine upperSemicontinuous_sSup_of_compact
      (fun q : (τ × Plane) × Drift => {w ∈ sols (fun x => q.2 (x + q.1.2)) V | w x₀ = 1})
      (fun q w => Φ q.1.1 w) (fun q => ?_) (fun q => ?_) fun q u w hw hu => ?_
    · have h := (hne _ (hb q).1 (hb q).2).image (Φ q.1.1)
      rw [← image_normalized hhom hs hx₀] at h
      exact image_nonempty.1 h
    · rw [image_normalized hhom hs hx₀]
      exact hbd _ (hb q).1 (hb q).2 _
    · have h1 : Tendsto (fun n => (u n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hu
      have h2 : Tendsto (fun n => (u n).1.2) atTop (𝓝 q.1.2) :=
        ((continuous_snd.comp continuous_fst).tendsto q).comp hu
      have h3 : Tendsto (fun n => (u n).1.1) atTop (𝓝 q.1.1) :=
        ((continuous_fst.comp continuous_fst).tendsto q).comp hu
      obtain ⟨k, hk, hlim⟩ := exists_subseq_ae h1 h2 hV.measurableSet hVb
      obtain ⟨w₀, hw₀, h4, j, hj, hl⟩ := exists_limit hP hη hV hc.isPreconnected hcont hs hx₀
        (βs := fun n x => (u (k n)).2 (x + (u (k n)).1.2)) (β := fun x => q.2 (x + q.1.2))
        (fun n => hb _) (hb q).1 (hb q).2 hlim (h3.comp hk.tendsto_atTop)
        (w := fun n => w (k n)) fun n => hw (k n)
      exact ⟨w₀, ⟨hw₀, h4⟩, fun n => k (j n), hk.comp hj, hl⟩
  refine ⟨fun b => ⟨hne b b.measurable_coe b.norm_value_le,
    hbd b b.measurable_coe b.norm_value_le⟩, fun v => Drift.measurable_sigma ?_ fun b => ?_, hm⟩
  · have h := hm.comp (measurable_prodMk_left (x := (v, (0 : Plane))))
    simpa only [Function.comp_def, add_zero] using h
  · have h : (Drift.cut V b : Plane → Plane) =ᵐ[volume.restrict V] b := by
      filter_upwards [ae_restrict_of_ae (Drift.cut_ae_eq b hV.measurableSet),
        ae_restrict_mem hV.measurableSet] with x hx hxV
      rw [hx, indicator_of_mem hxV]
    rcases hs with rfl | rfl
    · rw [posSols_congr h]
    · rw [fluxSols_congr h]

end PlanarDrift
