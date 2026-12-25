module

public import PlanarDrift.Proofs.Density.Suprema.Exists

/-! `localSol` (difference V7, §9.2) is a positive solution of `𝓛* w = 0` in the small disk, for
`Density.LocalTerm`. If it were zero there, then by duality the solution `h` of `𝓛 h = 1` in the
small disk, `𝓛 h = 0` in the annulus, with zero boundary values would vanish in the annulus. Tested
with a positive solution of the adjoint equation this is a contradiction. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DensitySup

theorem memLp_drift_mul {η : ℝ} {b : Plane → Plane} (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1)
    {μ : Measure Plane} {u : Plane → ℝ} (hu : MemLp u 2 μ) :
    MemLp (fun x => (η * u x) • b x) 2 μ := by
  have h1 : MemLp (fun x => η * u x) 2 μ := hu.const_mul η
  refine MemLp.mono h1 (h1.aestronglyMeasurable.smul hbm.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb x)

theorem memLp_drift_inner {η : ℝ} {b : Plane → Plane} (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1)
    {μ : Measure Plane} {p : Plane → Plane} (hp : MemLp p 2 μ) :
    MemLp (fun x => η * ⟪b x, p x⟫) 2 μ := by
  refine MemLp.of_le_mul (c := |η|) hp
    (aestronglyMeasurable_const.mul (hbm.aestronglyMeasurable.inner hp.aestronglyMeasurable))
    (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (abs_nonneg _)
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

/-- The adjoint equation, tested with functions in `H¹₀`. -/
theorem adjoint_eq_h10 {U : Set Plane} {η : ℝ} {b p : Plane → Plane} {f w : Plane → ℝ}
    (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) (hw : IsH1 U w p)
    (hf : MemLp f 2 (volume.restrict U)) (h : IsWeakAdjointSol U η b 0 f w p) {v : Plane → ℝ}
    {q : Plane → Plane} (hv : IsH10 U v q) :
    ∫ x in U, ⟪p x + (η * w x) • b x, q x⟫ = ∫ x in U, f x * v x := by
  have h1 := DirichletAux.eq_of_isTest (h := 0) (g := 0) (q := f)
    (hw.gradMemLp.add (memLp_drift_mul (η := η) hbm hb hw.memLp)) MemLp.zero MemLp.zero hf
    (fun φ hφ => by simpa using h φ hφ) hv
  simpa using h1

/-- The equation, tested with functions in `H¹₀`. -/
theorem drift_eq_h10 {U : Set Plane} {η : ℝ} {b p : Plane → Plane} {f u : Plane → ℝ}
    (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) (hu : IsH1 U u p)
    (hf : MemLp f 2 (volume.restrict U)) (h : IsWeakDriftSol U η b 0 f u p) {v : Plane → ℝ}
    {q : Plane → Plane} (hv : IsH10 U v q) :
    ∫ x in U, (⟪p x, q x⟫ + η * ⟪b x, p x⟫ * v x) = ∫ x in U, f x * v x := by
  have h1 := DirichletAux.eq_of_isTest (g := 0) (q := f) hu.gradMemLp MemLp.zero
    (memLp_drift_inner (η := η) hbm hb hu.gradMemLp) hf
    (fun φ hφ => by simpa using h φ hφ) hv
  simpa using h1

theorem memLp_indicator_one {U A : Set Plane} (hU : Bornology.IsBounded U)
    (hA : MeasurableSet A) : MemLp (A.indicator (1 : Plane → ℝ)) 2 (volume.restrict U) := by
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.measure_lt_top⟩
  refine MemLp.of_bound (measurable_one.indicator hA).aestronglyMeasurable 1
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

theorem indicator_one_nonneg (A : Set Plane) (x : Plane) : 0 ≤ A.indicator (1 : Plane → ℝ) x :=
  indicator_nonneg (fun _ _ => zero_le_one) x

theorem localSol_nonneg (η : ℝ) (b : Plane → Plane) (t : ℝ) (a x : Plane) :
    0 ≤ localSol η b t a x :=
  integral_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (indicator_one_nonneg _ _)

theorem localSol_mem (hA : Killed.Adjoint.Stmt) (hS : Killed.Solves.Stmt) (hD : Killed.Data.Stmt)
    (hC : Good.Comparison.Stmt) {η : ℝ} (hη : 0 ≤ η) {b : Plane → Plane} (hbm : Measurable b)
    (hb : ∀ x, ‖b x‖ ≤ 1) {t : ℝ} (ht : 0 < t) (a : Plane) :
    localSol η b t a ∈ posSols η b (ball a t) := by
  set U := ball a (2 * t)
  set D := ball a t
  set f : Plane → ℝ := Dᶜ.indicator 1 with hf
  set g : Plane → ℝ := D.indicator 1 with hg
  have hUo : IsOpen U := isOpen_ball
  have hDU : D ⊆ U := ball_subset_ball (by linarith)
  have hDUc : closedBall a t ⊆ U := closedBall_subset_ball (by linarith)
  have hDm : MeasurableSet D := measurableSet_ball
  have hfL : MemLp f 2 (volume.restrict U) := memLp_indicator_one isBounded_ball hDm.compl
  have hgL : MemLp g 2 (volume.restrict U) := memLp_indicator_one isBounded_ball hDm
  obtain ⟨-, -, hwc, p, hwp, hweq, -⟩ := hA U η 0 b hUo (Or.inr ⟨le_rfl, isBounded_ball⟩) hbm hb
    f hfL
  obtain ⟨-, -, hhc, q, hhq, hheq, -⟩ := hS U η 0 b hUo (Or.inr ⟨le_rfl, isBounded_ball⟩) hbm hb
    g hgL
  change ContinuousOn (localSol η b t a) U at hwc
  change IsH10 U (localSol η b t a) p at hwp
  change IsWeakAdjointSol U η b 0 f (localSol η b t a) p at hweq
  set w := localSol η b t a
  set h := killedSol U η b 0 g with hh
  have hw0 : ∀ x, 0 ≤ w x := localSol_nonneg η b t a
  have hh0 : ∀ x, 0 ≤ h x := fun x => integral_nonneg (indicator_one_nonneg _)
  -- the equation in the small disk
  have hsol : IsAdjointSol η b D w p := by
    refine ⟨hwc.mono hDU, fun z l hz => hwp.toIsH1.mono (Spaces.isOpen_openSquare z l)
      ((subset_closure.trans hz).trans hDU), fun φ hφ => ?_⟩
    rw [setIntegral_fluxTest_mono hUo.measurableSet hDU hφ.isFluxTest]
    have h1 := hweq φ (hφ.mono hDU)
    simp only [zero_mul, add_zero] at h1
    rw [h1]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ D
    · simp [hf, hx]
    · simp [hφ.eq_zero_of_notMem hx]
  refine ⟨⟨p, hsol⟩, (zero_or_pos hη isOpen_ball (convex_ball a t).isPreconnected hbm hb hsol
    fun x _ => hw0 x).resolve_left fun hz => ?_⟩
  -- duality
  have e1 := adjoint_eq_h10 hbm hb hwp.toIsH1 hfL hweq hhq
  have e2 := drift_eq_h10 hbm hb hhq.toIsH1 hgL hheq hwp
  have e3 : ∫ x in U, g x * w x = 0 := integral_eq_zero_of_ae (ae_of_all _ fun x => by
    by_cases hx : x ∈ D
    · simp [hz x hx]
    · simp [hg, hx])
  have e4 : ∫ x in U, f x * h x = 0 := by
    rw [← e1, ← e3, ← e2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [inner_add_left, real_inner_smul_left, real_inner_comm (p x)]
    ring
  have e5 : ∀ᵐ x ∂volume.restrict U, f x * h x = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (indicator_one_nonneg _ _) (hh0 x))
      (hfL.integrable_mul hhq.memLp)).1 e4
  have e6 : ∀ᵐ x ∂volume.restrict U, x ∉ D → q x = 0 := by
    filter_upwards [e5, IsH1.grad_eq_zero_of_eq_zero hUo hhq.toIsH1] with x h1 h2 hx
    exact h2 (by simpa [hf, hx] using h1)
  -- the test with a positive solution
  obtain ⟨v, pv, hvH, hv, hvpos⟩ := exists_posSol_ball hD hC hη hbm hb a
    (show 0 < 2 * t by linarith)
  have hvw : IsWeakAdjointSol U η b 0 0 v pv := fun φ hφ => by simpa using hv.eqn φ hφ
  have e7 := adjoint_eq_h10 hbm hb hvH MemLp.zero hvw hhq
  obtain ⟨χ, hχ, hχ1⟩ := Spaces.exists_isTest_one_nhds (isCompact_closedBall a t) hUo hDUc
  have hcut := Bg.H1Cutoff.proof U hUo v pv χ hvH hχ
  have e8 := drift_eq_h10 hbm hb hhq.toIsH1 hgL hheq hcut
  have e9 : ∫ x in U, g x * (χ x * v x) = 0 := by
    rw [← e8]
    simp only [Pi.zero_apply, zero_mul, integral_zero] at e7
    rw [← e7]
    refine integral_congr_ae ?_
    filter_upwards [e6] with x hx
    by_cases hxD : x ∈ D
    · have h1 := hχ1 x (ball_subset_closedBall hxD)
      have h2 : ∇ χ x = 0 := by
        rw [gradient, h1.fderiv_eq]
        simp
      rw [h1.eq_of_nhds, h2, inner_add_left, real_inner_smul_left, one_smul, smul_zero, add_zero,
        real_inner_comm (pv x), real_inner_comm (q x) (b x)]
      ring
    · simp [hx hxD]
  have e10 : ∫ x in D, v x = 0 := by
    rw [← e9, ← integral_indicator hUo.measurableSet, ← integral_indicator hDm]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hxD : x ∈ D
    · simp [hg, hxD, hDU hxD, (hχ1 x (ball_subset_closedBall hxD)).eq_of_nhds]
    · by_cases hxU : x ∈ U <;> simp [hg, hxD, hxU]
  have hvi : IntegrableOn v D :=
    ((hv.continuousOn.mono hDUc).integrableOn_compact (isCompact_closedBall a t)).mono_set
      ball_subset_closedBall
  have e11 : 0 < ∫ x in D, v x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (by
      filter_upwards [ae_restrict_mem hDm] with x hx
      exact (hvpos x (hDU hx)).le) hvi]
    refine (measure_ball_pos volume a ht).trans_le (measure_mono fun x hx => ?_)
    exact ⟨(hvpos x (hDU hx)).ne', hx⟩
  exact e11.ne' e10

end DensitySup

end PlanarDrift
