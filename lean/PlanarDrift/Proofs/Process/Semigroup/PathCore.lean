module

public import MarkovProcess.Parameterized.ContinuousProcessProperties

/-! Laws on continuous paths from transition probabilities with a bound of the fourth moment, in a
metric space and with a parameter; used for `Bg.PathKernel.Stmt`. The
construction is `ParameterizedSubMarkovKernelSemigroup.IsConservative.continuousProcess` of the
library MarkovProcess. New here: the bound of the moments gives the continuity in time on `C₀`. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology MarkovProcess
open scoped ENNReal NNReal ZeroAtInfty

namespace PlanarDrift.Semigroup

universe u

section Orbits

variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]

/-- One step in time moves a function of `C₀` by `ε + C h²`. -/
private theorem norm_c0Operator_sub_le (P : SubMarkovKernelSemigroup α) (hP : P.IsConservative)
    (hC0 : P.MapsC0) {M : ℝ≥0}
    (hmom : ∀ (h : ℝ≥0) (x : α), ∫⁻ y, edist y x ^ 4 ∂(P h x) ≤ M * (h : ℝ≥0∞) ^ 2)
    (f : C₀(α, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ≥0, ‖P.c0Operator hC0 h f - f‖ ≤ ε + C * (h : ℝ) ^ 2 := by
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.1
    (ZeroAtInftyContinuousMap.uniformContinuous f) ε hε
  set C : ℝ := 2 * ‖f‖ / δ ^ 4 with hC
  have hC0' : 0 ≤ C := by positivity
  refine ⟨C * M, by positivity, fun h => ?_⟩
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
  have hprob : IsProbabilityMeasure (P h x) := ⟨hP h x⟩
  have hnorm : ∀ y, ‖f y‖ ≤ ‖f‖ := fun y => by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact f.toBCF.norm_coe_le_norm y
  have hpt : ∀ y, ‖f y - f x‖ₑ ≤ ENNReal.ofReal ε + ENNReal.ofReal C * edist y x ^ 4 := by
    intro y
    rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_mul hC0',
      ← ENNReal.ofReal_add hε.le (by positivity), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hy : dist y x < δ
    · have := (hf hy).le
      rw [dist_eq_norm] at this
      exact this.trans (le_add_of_nonneg_right (by positivity))
    · have h1 : ‖f y - f x‖ ≤ 2 * ‖f‖ :=
        (norm_sub_le _ _).trans (by linarith [hnorm y, hnorm x])
      have h2 : δ ^ 4 ≤ dist y x ^ 4 := pow_le_pow_left₀ hδ.le (not_lt.1 hy) 4
      have h3 : 2 * ‖f‖ ≤ C * dist y x ^ 4 := by
        rw [hC, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
  have hint : Integrable (fun y => f y) (P h x) := f.toBCF.integrable _
  have heq : (P.c0Operator hC0 h f - f).toBCF x = ∫ y, (f y - f x) ∂(P h x) := by
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
    rfl
  rw [heq]
  have hle : ‖∫ y, (f y - f x) ∂(P h x)‖ₑ ≤ ENNReal.ofReal (ε + C * M * (h : ℝ) ^ 2) := by
    calc ‖∫ y, (f y - f x) ∂(P h x)‖ₑ ≤ ∫⁻ y, ‖f y - f x‖ₑ ∂(P h x) :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, (ENNReal.ofReal ε + ENNReal.ofReal C * edist y x ^ 4) ∂(P h x) :=
          lintegral_mono hpt
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal C * (M * (h : ℝ≥0∞) ^ 2) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact hmom h x
      _ = ENNReal.ofReal (ε + C * M * (h : ℝ) ^ 2) := by
          rw [ENNReal.ofReal_add hε.le (by positivity), mul_assoc, ENNReal.ofReal_mul hC0',
            ENNReal.ofReal_mul M.coe_nonneg,
            ENNReal.ofReal_pow h.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_coe_nnreal]
  rw [← ofReal_norm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle

/-- The bound of the fourth moment, uniform in the starting point, gives continuity in time in the
norm of `C₀`. -/
private theorem hasContinuousC0Orbits (P : SubMarkovKernelSemigroup α) (hP : P.IsConservative)
    (hC0 : P.MapsC0) {M : ℝ≥0}
    (hmom : ∀ (h : ℝ≥0) (x : α), ∫⁻ y, edist y x ^ 4 ∂(P h x) ≤ M * (h : ℝ≥0∞) ^ 2) :
    P.HasContinuousC0Orbits hC0 := by
  intro f
  rw [Metric.continuous_iff]
  intro b ε hε
  obtain ⟨C, hC, hstep⟩ := norm_c0Operator_sub_le P hP hC0 hmom f (half_pos hε)
  have hδ : 0 < min 1 (ε / (2 * (C + 1))) := by positivity
  refine ⟨_, hδ, fun a hab => ?_⟩
  have key : ∀ c d : ℝ≥0, c ≤ d → dist c d < min 1 (ε / (2 * (C + 1))) →
      dist (P.c0Operator hC0 d f) (P.c0Operator hC0 c f) < ε := by
    intro c d hcd hlt
    have h0 : dist c d = ((d - c : ℝ≥0) : ℝ) := by
      rw [NNReal.dist_eq, NNReal.coe_sub hcd, abs_sub_comm, abs_of_nonneg]
      exact sub_nonneg.2 (NNReal.coe_le_coe.2 hcd)
    rw [h0] at hlt
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hlt
    set h : ℝ≥0 := d - c with hh
    have hop : P.c0Operator hC0 d f = P.c0Operator hC0 c (P.c0Operator hC0 h f) := by
      rw [← add_tsub_cancel_of_le hcd, SubMarkovKernelSemigroup.c0Operator_add]
      rfl
    rw [dist_eq_norm, hop, ← map_sub]
    have hsq : (h : ℝ) ^ 2 ≤ h := by nlinarith [h.coe_nonneg, h1.le]
    have h3 : (h : ℝ) * (2 * (C + 1)) < ε := (lt_div_iff₀ (by positivity)).1 h2
    calc _ ≤ ‖P.c0Operator hC0 c‖ * ‖P.c0Operator hC0 h f - f‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (ε / 2 + C * (h : ℝ) ^ 2) :=
          mul_le_mul (P.norm_c0Operator_le hC0 c) (hstep h) (norm_nonneg _) zero_le_one
      _ < ε := by nlinarith [mul_le_mul_of_nonneg_left hsq hC, h.coe_nonneg]
  rcases le_total a b with h | h
  · rw [dist_comm]
    exact key a b h hab
  · exact key b a h (by rwa [dist_comm])

end Orbits

variable {Θ : Type u} [MeasurableSpace Θ] {α : Type*} [MetricSpace α] [CompleteSpace α]
  [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α] [Nonempty α]
  [LocallyCompactSpace α]

/-- Kolmogorov's construction in a metric space, with a parameter; the constant `M` of the moments
may depend on the parameter. -/
theorem exists_pathKernel (T : Kernel ((Θ × ℝ≥0) × α) α) (hM : IsMarkovKernel T)
    (h0 : ∀ ϑ x, T ((ϑ, 0), x) = Measure.dirac x)
    (hadd : ∀ ϑ s t x, T ((ϑ, s + t), x) = (T ((ϑ, s), x)).bind fun y => T ((ϑ, t), y))
    (hC0 : ∀ ϑ t (f : C₀(α, ℝ)), Continuous (fun x => ∫ y, f y ∂(T ((ϑ, t), x))) ∧
      Tendsto (fun x => ∫ y, f y ∂(T ((ϑ, t), x))) (cocompact α) (𝓝 0))
    (hmom : ∀ ϑ, ∃ M : ℝ≥0, ∀ (h : ℝ≥0) (x : α),
      ∫⁻ y, edist y x ^ 4 ∂(T ((ϑ, h), x)) ≤ M * (h : ℝ≥0∞) ^ 2) :
    ∃ P : Kernel (Θ × α) (ContinuousPath α), IsMarkovKernel P ∧
      (∀ ϑ x, ∀ᵐ ω ∂(P (ϑ, x)), ω 0 = x) ∧
      ∀ ϑ x (s t : ℝ≥0) (A : Set (ContinuousPath α)) (B : Set α),
        MeasurableSet[ContinuousPath.canonicalFiltration (alpha := α) s] A → MeasurableSet B →
        P (ϑ, x) (A ∩ {ω | ω (s + t) ∈ B}) = ∫⁻ ω in A, T ((ϑ, t), ω s) B ∂(P (ϑ, x)) := by
  let K : ParameterizedSubMarkovKernelSemigroup Θ α :=
    { kernel := fun ϑ t => T.comap (fun x => ((ϑ, t), x)) (by fun_prop)
      measurable_kernel := T.measurable.comp
        (f := fun q : Θ × (ℝ≥0 × α) => ((q.1, q.2.1), q.2.2)) (by fun_prop)
      kernel_zero := fun ϑ => Kernel.ext fun x => by
        rw [Kernel.comap_apply, h0, Kernel.id_apply]
      kernel_add := fun ϑ s t => Kernel.ext fun x => by
        rw [Kernel.comap_apply, hadd, Kernel.comp_apply]
        rfl
      isSubMarkovKernel := fun ϑ t x => by
        rw [Kernel.comap_apply]
        exact prob_le_one }
  have hKT : ∀ ϑ t x, K.toSubMarkovKernelSemigroup ϑ t x = T ((ϑ, t), x) := fun _ _ _ => rfl
  have hK : K.IsConservative := fun ϑ t x => by
    rw [hKT]
    exact measure_univ
  have hreg : K.KolmogorovRegular hK := fun ϑ => by
    obtain ⟨M, hM⟩ := hmom ϑ
    refine SubMarkovKernelSemigroup.IsConservative.kolmogorovRegular_of_hasKolmogorovMoments
      (K.toSubMarkovKernelSemigroup ϑ) (hK ϑ) (p := 4) (q := 2) (M := M)
      ⟨by norm_num, by norm_num, fun h x => ?_⟩
    have := hM h x
    simpa only [ENNReal.rpow_ofNat] using! this
  have hFeller : ∀ ϑ, (K.toSubMarkovKernelSemigroup ϑ).IsFellerKernelSemigroup := fun ϑ => by
    obtain ⟨M, hM⟩ := hmom ϑ
    exact ⟨hC0 ϑ, hasContinuousC0Orbits _ (hK ϑ) (hC0 ϑ) hM⟩
  let P := ParameterizedSubMarkovKernelSemigroup.IsConservative.continuousProcess K hK
  have hev : ∀ t : ℝ≥0, Measurable fun ω : ContinuousPath α => ω t := fun t =>
    ContinuousPath.measurable_coordinateProcess (alpha := α) t
  have hevB : ∀ (t : ℝ≥0) (B : Set α), MeasurableSet B →
      MeasurableSet {ω : ContinuousPath α | ω t ∈ B} := fun t B hB => hev t hB
  have hstart : ∀ ϑ x, (P (ϑ, x)).map (fun ω => ω 0) = Measure.dirac x := fun ϑ x =>
    ParameterizedSubMarkovKernelSemigroup.IsConservative.continuousProcess_map_eval_zero
      K hK hreg ϑ x
  have hone : ∀ ϑ x (t : ℝ≥0) (B : Set α), MeasurableSet B →
      P (ϑ, x) {ω | ω t ∈ B} = T ((ϑ, t), x) B := by
    intro ϑ x t B hB
    have h := congrArg (fun m : Measure (ContinuousPath α) => m {ω | ω 0 ∈ B})
      (ParameterizedSubMarkovKernelSemigroup.IsConservative.continuousProcess_map_shift
        K hK hFeller hreg ϑ x t)
    have hPm : Measurable fun y => P (ϑ, y) := P.measurable.comp measurable_prodMk_left
    beta_reduce at h
    rw [Measure.map_apply (ContinuousPath.measurable_shift_fixed t) (hevB 0 B hB),
      Measure.bind_apply (hevB 0 B hB) hPm.aemeasurable] at h
    have h2 : ∀ y, P (ϑ, y) {ω | ω 0 ∈ B} = B.indicator 1 y := fun y => by
      rw [← Measure.dirac_apply' y hB, ← hstart ϑ y, Measure.map_apply (hev 0) hB]
      rfl
    have h3 : (∫⁻ y, P (ϑ, y) {ω | ω 0 ∈ B} ∂(K.toSubMarkovKernelSemigroup ϑ t x)) =
        T ((ϑ, t), x) B := by
      simp only [h2]
      rw [lintegral_indicator_one hB, hKT]
    refine Eq.trans ?_ (h.trans h3)
    refine congrArg _ (Set.ext fun ω => ?_)
    change ω t ∈ B ↔ ω (t + 0) ∈ B
    rw [add_zero]
  refine ⟨P, inferInstance, fun ϑ x => ?_, fun ϑ x s t A B hA hB => ?_⟩
  · have h : ∀ᵐ y ∂((P (ϑ, x)).map fun ω => ω 0), y = x := by
      rw [hstart]
      exact (ae_dirac_iff (measurableSet_singleton x)).2 rfl
    exact ae_of_ae_map (hev 0).aemeasurable h
  · have hAm : MeasurableSet A := ContinuousPath.canonicalFiltration.le s _ hA
    have h := congrArg (fun m : Measure (ContinuousPath α) => m {ω | ω t ∈ B})
      (ParameterizedSubMarkovKernelSemigroup.IsConservative.continuousProcess_restrict_map_shift
        K hK hFeller hreg ϑ x s A hA)
    beta_reduce at h
    rw [Measure.map_apply (ContinuousPath.measurable_shift_fixed s) (hevB t B hB),
      Measure.bind_apply (hevB t B hB) (Kernel.aemeasurable _),
      Measure.restrict_apply (ContinuousPath.measurable_shift_fixed s (hevB t B hB)),
      inter_comm] at h
    refine h.trans (lintegral_congr fun ω => ?_)
    rw [Kernel.comap_apply]
    exact hone ϑ (ω s) t B hB

end PlanarDrift.Semigroup
