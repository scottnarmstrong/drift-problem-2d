-- Adapted from an unpublished Lean project of S. Armstrong.
module

public import PlanarDrift.Proofs.Bg.Spaces.Facts

/-! Facts on `H¹` for the target `Bg.Harnack` (`b.harnack.classical`, §9.2): test functions
near a function of `H¹` on a disk, the positive part of `u - M`, a smooth positive part. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.HarnackProof

/-- An `H¹(U)` function is, on a disk whose closure lies in `U`, the limit in `H¹` of test
functions of `U`. -/
theorem exists_approx {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ} {p : Plane → Plane}
    (hu : IsH1 U u p) {x : Plane} {a : ℝ} (hxa : Metric.closedBall x a ⊆ U) :
    ∃ f : ℕ → Plane → ℝ, (∀ n, IsTest U (f n)) ∧
      Tendsto (fun n => eLpNorm (fun y => f n y - u y) 2 (volume.restrict (Metric.ball x a)))
        atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun y => ∇ (f n) y - p y) 2 (volume.restrict (Metric.ball x a)))
        atTop (𝓝 0) := by
  obtain ⟨θ, hθ, hθ1⟩ :=
    Spaces.exists_isTest_one_nhds (isCompact_closedBall x a) hU hxa
  obtain ⟨f, hf, h1, h2⟩ := (Bg.H1Cutoff.proof U hU u p θ hu hθ).approx
  have hsub : Metric.ball x a ⊆ U := Metric.ball_subset_closedBall.trans hxa
  have hμ : volume.restrict (Metric.ball x a) ≤ volume.restrict U :=
    Measure.restrict_mono hsub le_rfl
  have hone : ∀ y ∈ Metric.ball x a, θ y = 1 ∧ ∇ θ y = 0 := by
    intro y hy
    have h := hθ1 y (Metric.ball_subset_closedBall hy)
    refine ⟨h.self_of_nhds, ?_⟩
    rw [gradient, h.fderiv_eq]
    simp
  have hae := ae_restrict_mem (μ := volume) (measurableSet_ball (x := x) (ε := a))
  refine ⟨f, hf, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    refine (le_of_eq (eLpNorm_congr_ae (hae.mono fun y hy => ?_))).trans (eLpNorm_mono_measure _ hμ)
    simp only [(hone y hy).1, one_mul]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => ?_
    refine (le_of_eq (eLpNorm_congr_ae (hae.mono fun y hy => ?_))).trans (eLpNorm_mono_measure _ hμ)
    simp only [(hone y hy).1, (hone y hy).2, one_smul, smul_zero, add_zero]

/-- The positive part of `u - M` is in `H¹` of a bounded open set. -/
theorem isH1_posPart {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U) {u : Plane → ℝ}
    {p : Plane → Plane} (hu : IsH1 U u p) (M : ℝ) :
    IsH1 U (fun x => max (u x - M) 0) ({x | M < u x}.indicator p) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have h := (Bg.PositivePart.proof U hU _ _).1 (hu.sub (IsH1.const M))
  have e : {x | 0 < u x - M} = {x | M < u x} := by
    ext x
    exact sub_pos
  simp only [Pi.sub_apply, sub_zero] at h
  rw [e] at h
  exact h

/-- A smooth function which vanishes on `(-∞, 0]`, is the identity on `[1, ∞)` and has a bounded
derivative. -/
theorem exists_smoothPos : ∃ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ (∀ t ≤ 0, F t = 0) ∧
    (∀ t ≤ 0, deriv F t = 0) ∧ (∀ t, 1 < t → deriv F t = 1) ∧
    (∀ δ t : ℝ, 0 < δ → |δ * F (t / δ) - max t 0| ≤ δ) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv F t| ≤ C := by
  set F : ℝ → ℝ := fun t => t * Real.smoothTransition t with hF
  have hs : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_id.mul Real.smoothTransition.contDiff
  have h0 : ∀ t ≤ 0, F t = 0 := fun t ht => by
    simp only [hF, Real.smoothTransition.zero_of_nonpos ht, mul_zero]
  have h1 : ∀ t, 1 ≤ t → F t = t := fun t ht => by
    simp only [hF, Real.smoothTransition.one_of_one_le ht, mul_one]
  have hd0 : ∀ t < 0, deriv F t = 0 := by
    intro t ht
    have : F =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      eventually_of_mem (Iio_mem_nhds ht) fun s hs => h0 s (le_of_lt hs)
    rw [this.deriv_eq, deriv_const]
  have hd1 : ∀ t, 1 < t → deriv F t = 1 := by
    intro t ht
    have : F =ᶠ[𝓝 t] fun s => s :=
      eventually_of_mem (Ioi_mem_nhds ht) fun s hs => h1 s (le_of_lt hs)
    rw [this.deriv_eq, deriv_id'']
  have hdc : Continuous (deriv F) := hs.continuous_deriv (by simp)
  have hd00 : ∀ t ≤ 0, deriv F t = 0 := by
    intro t ht
    have hcl : IsClosed {s : ℝ | deriv F s = 0} := isClosed_eq hdc continuous_const
    have h := closure_minimal (s := Iio (0 : ℝ)) (fun s hs => hd0 s hs) hcl
    rw [closure_Iio] at h
    exact h ht
  refine ⟨F, hs, h0, hd00, hd1, fun δ t hδ => ?_, ?_⟩
  · have hFt : δ * F (t / δ) = t * Real.smoothTransition (t / δ) := by
      simp only [hF]
      field_simp
    have hn := Real.smoothTransition.nonneg (t / δ)
    have hl := Real.smoothTransition.le_one (t / δ)
    rcases le_total t 0 with ht | ht
    · rw [hFt, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg ht hδ.le), mul_zero, max_eq_right ht, sub_self, abs_zero]
      exact hδ.le
    · rw [hFt, max_eq_left ht]
      rcases le_total δ t with htδ | htδ
      · rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr htδ), mul_one, sub_self,
          abs_zero]
        exact hδ.le
      · rw [abs_le]
        have := mul_le_mul_of_nonneg_left hl ht
        have := mul_nonneg ht hn
        constructor <;> linarith
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hdc.continuousOn
    refine ⟨max C 1, le_trans zero_le_one (le_max_right _ _), fun t => ?_⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [hd0 t ht, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
    · rw [hd00 0 le_rfl, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
    rcases le_or_gt t 1 with ht1 | ht1
    · exact le_max_of_le_left (by simpa using hC t ⟨ht.le, ht1⟩)
    · rw [hd1 t ht1, abs_one]; exact le_max_right _ _

end PlanarDrift.HarnackProof
