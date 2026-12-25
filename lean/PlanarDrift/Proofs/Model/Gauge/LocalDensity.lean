module

public import PlanarDrift.Proofs.Model.Gauge.LocalGrad

/-! The density of two drifts which are equal in a disk (for `Gauge.Local`, §5.2). By duality
`∫(ρ'-ρ)f = ∫ρ'F` with `F = r²η (b-b')·∇P_b f`; for the indicators `f` of small disks around `x` the
right side is small by `exists_grad_L1`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.GaugeLemmas

/-- The value of a continuous function from its integrals over small disks. -/
theorem abs_le_of_ball {g : Plane → ℝ} (hg : Continuous g) {x : Plane} {K a : ℝ}
    (h : ∀ s : ℝ, 0 < s → |∫ y in Metric.ball x s, g y| ≤
      K * Real.exp (a * s) * volume.real (Metric.ball x s)) : |g x| ≤ K := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.1 hg.continuousAt ε hε
  have h1 : ∀ s ∈ Ioo 0 δ, |g x| ≤ K * Real.exp (a * s) + ε := fun s hs => by
    have hV : 0 < volume.real (Metric.ball x s) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x hs.1).ne'
        (measure_ball_lt_top (μ := volume)).ne
    have ig : IntegrableOn g (Metric.ball x s) :=
      (hg.continuousOn.integrableOn_compact (isCompact_closedBall x s)).mono_set
        Metric.ball_subset_closedBall
    have ic : IntegrableOn (fun _ => g x) (Metric.ball x s) :=
      integrableOn_const (measure_ball_lt_top (μ := volume)).ne
    have h2 : |∫ y in Metric.ball x s, (g y - g x)| ≤ ε * volume.real (Metric.ball x s) := by
      have h9 : volume (Metric.ball x s) < ∞ := measure_ball_lt_top
      rw [← Real.norm_eq_abs]
      refine norm_setIntegral_le_of_norm_le_const h9 fun y hy => ?_
      have h4 := hgδ ((Metric.mem_ball.1 hy).trans hs.2)
      rw [dist_eq_norm] at h4
      exact h4.le
    rw [integral_sub ig ic, setIntegral_const, smul_eq_mul] at h2
    have h3 := h s hs.1
    have h5 : volume.real (Metric.ball x s) * |g x| ≤
        volume.real (Metric.ball x s) * (K * Real.exp (a * s) + ε) := by
      rw [← abs_of_pos hV, ← abs_mul, abs_of_pos hV]
      rw [abs_le] at h2 h3 ⊢
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    exact le_of_mul_le_mul_left h5 hV
  have h2 : Tendsto (fun s : ℝ => K * Real.exp (a * s) + ε) (nhdsWithin 0 (Ioi 0))
      (nhds (K + ε)) := by
    have : Continuous fun s : ℝ => K * Real.exp (a * s) + ε := by fun_prop
    have h3 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h3
  exact ge_of_tendsto h2 (mem_of_superset (Ioo_mem_nhdsGT hδ) h1)

/-- The third clause of `Gauge.Local`. -/
theorem local_density (hB : Resolvent.Born.Stmt) (hK : Resolvent.Kernel.Stmt)
    (hS : Resolvent.Solves.Stmt) (hU : Resolvent.Unique.Stmt) (hY : Bg.YukawaBasic.Stmt)
    (hC : Bg.YukawaConv.Stmt) (hD : Bg.YukawaDeriv.Stmt) (A : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (η r : ℝ) (b b' : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → Measurable b' → (∀ x, ‖b' x‖ ≤ 1) →
    ∀ (x : Plane) (m : ℝ), (∀ᵐ y ∂volume.restrict (Metric.ball x m), b y = b' y) →
      |density η b r x - density η b' r x| ≤ C * Real.exp (-(c * m / r)) := by
  obtain ⟨C₀, hC₀, hρ⟩ := exists_density_le hK A
  obtain ⟨C₁, κ, hC₁, hκ, hG⟩ := exists_grad_L1 hK hS hU hY hC hD A
  obtain ⟨C₂, -, hρc⟩ := Gauge.Density.proof_of hB hK A
  refine ⟨2 * |A| * C₀ * C₁, κ, by positivity, hκ,
    fun η r b b' hη hr hA hb hb1 hb' hb1' x m hbb => ?_⟩
  have c1 := (hρc η r b hη hr hA hb hb1).1
  have c2 := (hρc η r b' hη hr hA hb' hb1').1
  refine abs_le_of_ball (a := κ / r) (c1.sub c2) fun s hs => ?_
  set f : Plane → ℝ := (Metric.ball x s).indicator fun _ => (1 : ℝ) with hf
  have mf : Measurable f := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have bf : ∀ y, |f y| ≤ 1 := fun y => by
    by_cases hy : y ∈ Metric.ball x s <;> simp [hf, hy]
  have jf : Integrable f :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
      (integrableOn_const measure_ball_lt_top.ne)
  have hu : ContDiff ℝ 1 (resolventMean η b r f) := by
    obtain ⟨C₃, c₃, -, -, h⟩ := exists_solves hS A
    exact (h η r b hη hr hA hb hb1 f 1 mf.aestronglyMeasurable (.of_forall bf)).1
  set u := resolventMean η b r f with hud
  set F := diffSrc η r b' b u with hF
  have mF : AEStronglyMeasurable F volume := aesm_diffSrc hb' hb hu
  set V := volume.real (Metric.ball x s) with hV
  set R := 2 * (r ^ 2 * η) * Real.exp (-(κ * m / r)) * (C₁ / r * (Real.exp (κ * s / r) * V)) with hR
  have hR0 : 0 ≤ R := by positivity
  have h1 : ∫⁻ z, ‖F z‖ₑ ≤ ENNReal.ofReal R := by
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (2 * (r ^ 2 * η) * Real.exp (-(κ * m / r))) *
          (‖∇ u z‖ₑ * wt κ r x z) := by
          refine lintegral_mono_ae ?_
          filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 hbb] with z hz
          by_cases hzb : z ∈ Metric.ball x m
          · simp [hF, diffSrc, hz hzb]
          · rw [Metric.mem_ball, not_lt, dist_eq_norm] at hzb
            rw [← ofReal_norm, ← ofReal_norm, wt, ← ENNReal.ofReal_mul (norm_nonneg _),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ((abs_diffSrc_le hη hb1' hb1 u z).trans ?_)
            have h2 : 1 ≤ Real.exp (-(κ * m / r)) * Real.exp (κ * ‖z - x‖ / r) := by
              rw [← Real.exp_add]
              refine Real.one_le_exp ?_
              have : κ * m / r ≤ κ * ‖z - x‖ / r := by gcongr
              linarith
            calc _ = 2 * (r ^ 2 * η) * ‖∇ u z‖ * 1 := by ring
              _ ≤ 2 * (r ^ 2 * η) * ‖∇ u z‖ *
                  (Real.exp (-(κ * m / r)) * Real.exp (κ * ‖z - x‖ / r)) := by gcongr
              _ = _ := by ring
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hR,
            ENNReal.ofReal_mul (p := 2 * (r ^ 2 * η) * Real.exp (-(κ * m / r))) (by positivity)]
          exact mul_le_mul_right (hG η r b hη hr hA hb hb1 x s hs) _
  have jF : Integrable F := ⟨mF, h1.trans_lt ENNReal.ofReal_lt_top⟩
  have h2 : ∫ z, |F z| ≤ R := by
    have : ∫ z, |F z| = (∫⁻ z, ‖F z‖ₑ).toReal := integral_norm_eq_lintegral_enorm mF
    rw [this]
    exact ENNReal.toReal_le_of_le_ofReal hR0 h1
  obtain ⟨-, i1, e1⟩ := (Gauge.Duality.proof_of hK η r b hη hr hb hb1).2 f jf
  have hdual' := (Gauge.Duality.proof_of hK η r b' hη hr hb' hb1').2
  obtain ⟨-, i2, e2⟩ := hdual' f jf
  obtain ⟨-, i3, e3⟩ := hdual' F jF
  have e4 : (∫ z, resolventMean η b' r f z) - ∫ z, resolventMean η b r f z =
      ∫ z, density η b' r z * F z := by
    rw [← e3, ← integral_sub i2 i1]
    refine integral_congr_ae (.of_forall fun z => ?_)
    exact (mean_diff hS hU hη hr hb' hb1' hb hb1 mf.aestronglyMeasurable (.of_forall bf) z).1
  have e5 (g : Plane → ℝ) : ∫ y, g y * f y = ∫ y in Metric.ball x s, g y := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ Metric.ball x s <;> simp [hf, hy]
  have hi (g : Plane → ℝ) (hg : Continuous g) : IntegrableOn g (Metric.ball x s) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x s)).mono_set
      Metric.ball_subset_closedBall
  have h3 : |∫ z, density η b' r z * F z| ≤ C₀ * R := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := fun z => C₀ * |F z|) (jF.abs.const_mul C₀)
      (.of_forall fun z => ?_)).trans ?_
    · rw [norm_mul, Real.norm_of_nonneg (density_nonneg η b' r z), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hρ η r b' hη hr hA hb' hb1').2 z) (abs_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h2 hC₀.le
  have h4 : ∫ y in Metric.ball x s, (density η b r y - density η b' r y) =
      -∫ z, density η b' r z * F z := by
    rw [integral_sub (hi _ c1) (hi _ c2), ← e5, ← e5, ← e1, ← e2, ← e4]
    ring
  change |∫ y in Metric.ball x s, (density η b r y - density η b' r y)| ≤ _
  rw [h4, abs_neg]
  refine h3.trans ?_
  have h5 : η * r ≤ |A| := hA.trans (le_abs_self A)
  calc C₀ * R = 2 * (η * r) * C₀ * C₁ * Real.exp (-(κ * m / r)) *
        Real.exp (κ / r * s) * V := by
        rw [hR, show κ * s / r = κ / r * s by ring]
        field_simp
    _ ≤ _ := by gcongr

end PlanarDrift.GaugeLemmas
