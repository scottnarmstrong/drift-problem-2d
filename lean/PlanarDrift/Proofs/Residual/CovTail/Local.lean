module

public import PlanarDrift.Proofs.Flow.Comparison.Cov
public import PlanarDrift.Proofs.Residual.CovTail.Moments
public import PlanarDrift.Proofs.Residual.CovTail.Source

/-! For `Residual.CovTail`, §11.4: the localized variable `ξ = ∫ 𝖯_r^U f` is determined by the
drift in `U`. For two disks at distance at least one the localized variables are independent, and
the covariance of the variables `∫ 𝖯_r f`, `∫ 𝖯_r f'` is at most `C e^{-cd}`. -/

public section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace PlanarDrift.CovTail

variable {η r K : ℝ} {f f' : Drift → Plane → ℝ} {a a' : Plane}

/-- What is used about the function `F` of §11.4: the bound with the centre `a` in units of `r`, and
the value at a point depends on the drift at this point only. -/
structure IsSource (r K : ℝ) (a : Plane) (f : Drift → Plane → ℝ) : Prop where
  meas : Measurable fun q : Drift × Plane => f q.1 q.2
  le : ∀ b y, |f b y| ≤ K * Real.exp (-(1 / 4 * ‖r⁻¹ • y - a‖))
  cut : ∀ (U : Set Plane), MeasurableSet U → ∀ b, ∀ᵐ x, x ∈ U → f (Drift.cut U b) x = f b x

lemma IsSource.slice (h : IsSource r K a f) (b : Drift) : Measurable (f b) :=
  h.meas.comp measurable_prodMk_left

lemma IsSource.integrable (h : IsSource r K a f) (hr : 0 < r) (b : Drift) : Integrable (f b) :=
  ((integrable_exp_norm (by norm_num : (0 : ℝ) < 1 / 4) hr a).const_mul K).mono'
    (h.slice b).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact h.le b x)

/-- `ξ̃`, §11.4. -/
@[expose] noncomputable def full (η r : ℝ) (f : Drift → Plane → ℝ) (b : Drift) : ℝ :=
  ∫ x, resolventMean η b r (f b) x

/-- `ξ`, §11.4. -/
@[expose] noncomputable def inside (η r : ℝ) (U : Set Plane) (f : Drift → Plane → ℝ) (b : Drift) :
    ℝ := ∫ x, killedMean U η b r (f b) x

lemma full_sub_inside (hM : Model.Measurable.Stmt.{0}) (h : IsSource r K a f) (hη : 0 ≤ η)
    (hr : 0 < r) {U : Set Plane} (hU : IsOpen U) (b : Drift) :
    full η r f b - inside η r U f b =
      ∫ x, (resolventMean η b r (f b) x - killedMean U η b r (f b) x) := by
  have hd := (Gauge.Duality.proof η r b hη hr b.measurable_coe b.norm_value_le).2
  have h1 := (hd _ (h.integrable hr b)).2.1
  have h2 := (hd _ (h.integrable hr b).abs).2.1
  refine (integral_sub h1 (h2.mono' ?_ (.of_forall fun x => ?_))).symm
  · exact ((measurable_killedMean (η := η) hM hr hU h.meas).comp
      measurable_prodMk_left).aestronglyMeasurable
  · exact abs_killedMean_le hr b (h.slice b) (h.le b) U x

/-- The localized variable is determined by the drift in `U`. -/
lemma measurable_inside (hM : Model.Measurable.Stmt.{0}) (hS : Killed.Solves.Stmt)
    (hLoc : Killed.Local.Stmt) (h : IsSource r K a f) (hr : 0 < r) {U : Set Plane}
    (hU : IsOpen U) : Measurable[Drift.sigma U] (inside η r U f) := by
  refine Drift.measurable_sigma ?_ fun b => ?_
  · exact ((measurable_killedMean (η := η) hM hr hU h.meas).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure Plane))).measurable
  · refine integral_congr_ae (.of_forall fun x => ?_)
    have h1 : ∀ᵐ y ∂volume.restrict U, Drift.cut U b y = b y := by
      rw [ae_restrict_iff' hU.measurableSet]
      filter_upwards [Drift.cut_ae_eq b hU.measurableSet] with y hy hyU
      rw [hy, indicator_of_mem hyU]
    have h2 := (hLoc U η (r ^ 2)⁻¹ (Drift.cut U b) b hU (.inl (by positivity))
      (Drift.cut U b).measurable_coe (Drift.cut U b).norm_value_le b.measurable_coe
      b.norm_value_le h1).1 x
    have h3 : killedLaw U η (Drift.cut U b) r x = killedLaw U η b r x := by
      rw [killedLaw, killedLaw, h2]
    simp only [killedMean, h3]
    refine integral_congr_ae ?_
    have h4 : ∀ᵐ y ∂killedLaw U η b r x, y ∈ U := by
      rw [ae_iff]
      change killedLaw U η b r x Uᶜ = 0
      rw [killedLaw, Measure.smul_apply, KilledB.killedGreen_compl hS hU (.inl (by positivity))
        b.measurable_coe b.norm_value_le x, smul_zero]
    filter_upwards [h4, (KilledB.killedLaw_absolutelyContinuous U η b r x).ae_le
      (h.cut U hU.measurableSet b)] with y h5 h6
    exact h6 h5

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {Q C c κ : ℝ}

/-- The covariance of two variables with distant sources, §11.4. -/
theorem abs_cov_full_le (hM : Model.Measurable.Stmt.{0}) (hS : Killed.Solves.Stmt)
    (hO : Killed.Order.Stmt) (hLoc : Killed.Local.Stmt) (hμ : IsDriftLaw μ Q)
    (hD : Displaced μ η r C c) (hC : 0 ≤ C) (hη : 0 ≤ η) (hr : 0 < r) (hκ : 0 < κ)
    (hκc : 4 * κ ≤ c) (hκ8 : 8 * κ ≤ 1) (h : IsSource r K a f) (h' : IsSource r K a' f') {d : ℝ}
    (hd : 2 ≤ d)
    (hsep : ∀ x ∈ ball (r • a) (d * r), ∀ y ∈ ball (r • a') (d * r), 1 ≤ dist x y) :
    |cov[full η r f, full η r f'; μ]| ≤
      3 * (√(8 * (C + 1)) * expInt (κ / 2) * (K * r ^ 2)) ^ 2 * Real.exp (-(κ / 4 * d)) := by
  have hK0 : 0 ≤ K := const_nonneg (h.le 0)
  have hE := expInt_nonneg (κ / 2)
  set A := √(8 * (C + 1)) * expInt (κ / 2) * (K * r ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  set t := Real.exp (-(κ / 4 * d)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 := Real.exp_le_one_iff.2 (by
    rw [neg_nonpos]; positivity)
  have key {g : Drift → Plane → ℝ} {e : Plane} (hg : IsSource r K e g) :
      eLpNorm (full η r g) 2 μ ≤ ENNReal.ofReal A ∧
      eLpNorm (fun b => full η r g b - inside η r (ball (r • e) (d * r)) g b) 2 μ ≤
        ENNReal.ofReal (A * t) ∧ MemLp (full η r g) 2 μ ∧
      MemLp (inside η r (ball (r • e) (d * r)) g) 2 μ := by
    have h1 := eLpNorm_true_le (μ := μ) (η := η) hM hS hO hD hC hr hκ hκc hκ8 hg.meas hg.le
    have h2 := eLpNorm_sub_le (μ := μ) (η := η) hM hS hO hD hC hr hκ hκc hκ8 hg.meas hg.le hd
    simp only [← full_sub_inside hM hg hη hr isOpen_ball] at h2
    rw [show κ / 2 * (d / 2) = κ / 4 * d by ring] at h2
    have h3 : MemLp (full η r g) 2 μ := FlowComparison.memLp_of_le h1
    have h4 := FlowComparison.memLp_of_le h2
    refine ⟨h1, h2, h3, ?_⟩
    have e : inside η r (ball (r • e) (d * r)) g =
        full η r g - fun b => full η r g b - inside η r (ball (r • e) (d * r)) g b := by
      ext b; simp
    rw [e]
    exact h3.sub h4
  obtain ⟨k1, k2, k3, k4⟩ := key h
  obtain ⟨l1, l2, l3, l4⟩ := key h'
  have hind : IndepFun (inside η r (ball (r • a) (d * r)) f)
      (inside η r (ball (r • a') (d * r)) f') μ :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (hμ.independent _ _ isOpen_ball isOpen_ball hsep)
      (measurable_inside hM hS hLoc h' hr isOpen_ball).comap_le)
      (measurable_inside hM hS hLoc h hr isOpen_ball).comap_le
  have h1 := FlowComparison.abs_cov_sub_le k3 l3 k4 l4 hA0 (by positivity : 0 ≤ A * t) k1 l1 k2 l2
  rw [hind.covariance_eq_zero k4 l4, sub_zero] at h1
  refine h1.trans ?_
  calc A * t * (2 * A + A * t) = A ^ 2 * t * (2 + t) := by ring
    _ ≤ A ^ 2 * t * (2 + 1) := by gcongr
    _ = _ := by ring

end PlanarDrift.CovTail
