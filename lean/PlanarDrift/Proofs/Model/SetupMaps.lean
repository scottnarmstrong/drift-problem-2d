module

public import PlanarDrift.Proofs.Model.SetupSpace

/-! The maps of the space of drifts: cut-off, shifts, symmetries and dilations are continuous, and
they are what they say almost everywhere (`x.model.space`, `u.model.sigma`; §1.1, §1.8). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.Drift

/-- Drifts which converge almost everywhere converge in the space of drifts. -/
theorem tendsto_of_ae {u : ℕ → Drift} {b : Drift}
    (h : ∀ᵐ x, Tendsto (fun n => u n x) atTop (𝓝 (b x))) : Tendsto u atTop (𝓝 b) := by
  rw [isometry_toLp.isEmbedding.tendsto_nhds_iff, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3 : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h1 : ∀ᵐ x ∂driftWeight, Tendsto (fun n => u n x) atTop (𝓝 (b x)) := by
    rw [ae_driftWeight]; exact h
  have h4 (c : Drift) : (c : Plane → Plane) =ᵐ[driftWeight] c.toLp := by
    have := c.value_ae_eq
    rwa [EventuallyEq, ← ae_driftWeight] at this
  have h5 (n : ℕ) : eLpNorm (⇑(u n).toLp - ⇑b.toLp) 2 driftWeight =
      (∫⁻ x, ‖u n x - b x‖ₑ ^ (2 : ℝ) ∂driftWeight) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h2 h3
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)), ENNReal.toReal_ofNat]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [h4 (u n), h4 b] with x hx hx'
    simp only [Pi.sub_apply, ← hx, ← hx']
  simp only [Function.comp_def, h5]
  have h6 : Tendsto (fun n => ∫⁻ x, ‖u n x - b x‖ₑ ^ (2 : ℝ) ∂driftWeight) atTop (𝓝 0) := by
    have h7 : ∫⁻ x, (0 : ℝ≥0∞) ∂driftWeight = 0 := lintegral_zero
    rw [← h7]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 2 ^ (2 : ℝ)) (fun n => ?_)
      (fun n => .of_forall fun x => ?_) ?_ ?_
    · exact ((((u n).measurable_coe).sub b.measurable_coe).enorm).pow_const _
    · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      refine (enorm_sub_le).trans ?_
      have h8 (c : Drift) : ‖c x‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (c.norm_value_le x)
      exact (add_le_add (h8 _) (h8 _)).trans (by norm_num)
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _)
    · filter_upwards [h1] with x hx
      have h9 : Tendsto (fun n => ‖u n x - b x‖ₑ) atTop (𝓝 0) := by
        have := (hx.sub_const (b x)).enorm
        rwa [sub_self, enorm_zero] at this
      have := h9.ennrpow_const (2 : ℝ)
      rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  have h10 := h6.ennrpow_const (1 / 2 : ℝ)
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h10

/-- A map of the space of drifts is continuous if it preserves convergence almost everywhere. -/
theorem continuous_of_ae_ae {T : Drift → Drift}
    (h : ∀ (u : ℕ → Drift) (b : Drift), (∀ᵐ x, Tendsto (fun n => u n x) atTop (𝓝 (b x))) →
      ∀ᵐ x, Tendsto (fun n => T (u n) x) atTop (𝓝 (T b x))) : Continuous T :=
  continuous_of_ae fun u b hu => tendsto_of_ae (h u b hu)

variable (b : Drift)

theorem cut_ae_eq {U : Set Plane} (hU : MeasurableSet U) :
    (cut U b : Plane → Plane) =ᵐ[volume] U.indicator b := by
  refine ofField_ae_eq (b.measurable_coe.indicator hU).aestronglyMeasurable
    (.of_forall fun x => ?_)
  exact (norm_indicator_le_norm_self _ _).trans (b.norm_value_le x)

theorem shift_ae_eq (z : Plane) : (shift z b : Plane → Plane) =ᵐ[volume] fun x => b (x + z) :=
  ofField_ae_eq (b.measurable_coe.comp (measurable_add_const z)).aestronglyMeasurable
    (.of_forall fun _ => b.norm_value_le _)

theorem conj_ae_eq (O : Plane ≃ₗᵢ[ℝ] Plane) :
    (conj O b : Plane → Plane) =ᵐ[volume] fun x => O.symm (b (O x)) :=
  ofField_ae_eq (O.symm.continuous.measurable.comp
    (b.measurable_coe.comp O.continuous.measurable)).aestronglyMeasurable
    (.of_forall fun x => by rw [O.symm.norm_map]; exact b.norm_value_le _)

theorem dilate_ae_eq (S : ℝ) : (dilate S b : Plane → Plane) =ᵐ[volume] fun x => b (S • x) :=
  ofField_ae_eq (b.measurable_coe.comp (measurable_const_smul S)).aestronglyMeasurable
    (.of_forall fun _ => b.norm_value_le _)

variable {b}

theorem continuous_cut {U : Set Plane} (hU : MeasurableSet U) : Continuous (cut U) := by
  refine continuous_of_ae_ae fun u b h => ?_
  filter_upwards [h, cut_ae_eq b hU, ae_all_iff.2 fun n => cut_ae_eq (u n) hU] with x hx h1 h2
  simp only [h1, h2]
  by_cases hxU : x ∈ U
  · simpa only [indicator_of_mem hxU] using hx
  · simp only [indicator_of_notMem hxU, tendsto_const_nhds]

theorem continuous_shift (z : Plane) : Continuous (shift z) := by
  refine continuous_of_ae_ae fun u b h => ?_
  filter_upwards [(measurePreserving_add_right volume z).quasiMeasurePreserving.ae h,
    shift_ae_eq b z, ae_all_iff.2 fun n => shift_ae_eq (u n) z] with x hx h1 h2
  simpa only [h1, h2] using hx

theorem continuous_conj (O : Plane ≃ₗᵢ[ℝ] Plane) : Continuous (conj O) := by
  refine continuous_of_ae_ae fun u b h => ?_
  filter_upwards [O.measurePreserving.quasiMeasurePreserving.ae h,
    conj_ae_eq b O, ae_all_iff.2 fun n => conj_ae_eq (u n) O] with x hx h1 h2
  simp only [h1, h2]
  exact (O.symm.continuous.tendsto _).comp hx

theorem continuous_dilate {S : ℝ} (hS : S ≠ 0) : Continuous (dilate S) := by
  refine continuous_of_ae_ae fun u b h => ?_
  have h0 : ∀ᵐ x : Plane, Tendsto (fun n => u n (S • x)) atTop (𝓝 (b (S • x))) := by
    rw [ae_iff] at h ⊢
    have h1 := Measure.addHaar_preimage_smul (volume : Measure Plane) hS
      {x | ¬ Tendsto (fun n => u n x) atTop (𝓝 (b x))}
    rw [h, mul_zero] at h1
    exact h1
  filter_upwards [h0, dilate_ae_eq b S,
    ae_all_iff.2 fun n => dilate_ae_eq (u n) S] with x hx h1 h2
  simpa only [h1, h2] using hx

/-! ### The information of the drift in a set -/

theorem cut_cut {U V : Set Plane} (hU : MeasurableSet U) (hV : MeasurableSet V) (h : U ⊆ V)
    (b : Drift) : cut U (cut V b) = cut U b := by
  refine ext_ae ?_
  filter_upwards [cut_ae_eq (cut V b) hU, cut_ae_eq b hU, cut_ae_eq b hV] with x h1 h2 h3
  rw [h1, h2]
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, indicator_of_mem hx, h3, indicator_of_mem (h hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

theorem cut_univ (b : Drift) : cut univ b = b :=
  ext_ae ((cut_ae_eq b .univ).trans (by rw [indicator_univ]))

/-- Two drifts are equal almost everywhere in `U` if and only if their cut-offs are equal. -/
theorem cut_eq_cut_iff {U : Set Plane} (hU : MeasurableSet U) (b c : Drift) :
    cut U b = cut U c ↔ ∀ᵐ x ∂volume.restrict U, b x = c x := by
  rw [ae_restrict_iff' hU]
  constructor
  · intro h
    filter_upwards [cut_ae_eq b hU, cut_ae_eq c hU] with x h1 h2 hx
    rw [h, h2, indicator_of_mem hx, indicator_of_mem hx] at h1
    exact h1.symm
  · intro h
    refine ext_ae ?_
    filter_upwards [h, cut_ae_eq b hU, cut_ae_eq c hU] with x h0 h1 h2
    rw [h1, h2]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx, h0 hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]

theorem sigma_le {U : Set Plane} (hU : MeasurableSet U) :
    sigma U ≤ (inferInstance : MeasurableSpace Drift) :=
  (continuous_cut hU).measurable.comap_le

/-- **Locality.** A measurable function of the drift which does not change if the drift is set to
zero outside `U` is measurable for the information of the drift in `U`. -/
theorem measurable_sigma {U : Set Plane} {X : Type*} [MeasurableSpace X] {F : Drift → X}
    (hF : Measurable F) (h : ∀ b, F (cut U b) = F b) : Measurable[sigma U] F := by
  have h1 : F = F ∘ cut U := funext fun b => (h b).symm
  rw [h1]
  exact hF.comp (comap_measurable (cut U))

theorem sigma_mono {U V : Set Plane} (hU : MeasurableSet U) (hV : MeasurableSet V) (h : U ⊆ V) :
    sigma U ≤ sigma V := by
  have h1 : Measurable[sigma V] (cut U) :=
    measurable_sigma (continuous_cut hU).measurable fun b => cut_cut hU hV h b
  exact h1.comap_le

theorem sigma_univ : sigma univ = (inferInstance : MeasurableSpace Drift) :=
  le_antisymm (sigma_le .univ) fun s hs => ⟨s, hs, by ext b; rw [mem_preimage, cut_univ]⟩

end PlanarDrift.Drift
