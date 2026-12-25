module

public import PlanarDrift.Proofs.Density.AssemblyBasic
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Statements.Density.Disk
public import PlanarDrift.Statements.Density.Main
public import PlanarDrift.Statements.Density.Suprema
public import Mathlib.Analysis.Convex.Integral

/-! The target `Density.ThetaMoments`, (10.3), §10.1, from Proposition 4.8: Jensen's
inequality for the average over the disk, and Tonelli's theorem. -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace PlanarDrift

namespace DensityDisk

/-- The point `y - x`, if it is in the closed disk, and zero otherwise. -/
private noncomputable def clamp (d : ℝ) (hd : 0 ≤ d) (x y : Plane) : closedBall (0 : Plane) d :=
  ⟨(closedBall (0 : Plane) d).indicator id (y - x), by
    by_cases h : y - x ∈ closedBall (0 : Plane) d
    · rwa [indicator_of_mem h]
    · rw [indicator_of_notMem h]; exact mem_closedBall_self hd⟩

private theorem measurable_clamp (d : ℝ) (hd : 0 ≤ d) (x : Plane) : Measurable (clamp d hd x) :=
  Measurable.subtype_mk ((measurable_id.indicator measurableSet_closedBall).comp
    (measurable_id.sub_const x))

private theorem clamp_eq {d : ℝ} (hd : 0 ≤ d) {x y : Plane} (hy : y ∈ ball x d) :
    x + (clamp d hd x y : Plane) = y := by
  have h : y - x ∈ closedBall (0 : Plane) d := by
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact (mem_ball.1 hy).le
  simp only [clamp, indicator_of_mem h, id, add_sub_cancel]

private theorem measurable_ratio (hH : Density.HarnackRatio.Stmt) {η d : ℝ} (hη : 0 ≤ η)
    (hd : 0 < d) {β : Type*} [MeasurableSpace β] {a : β → closedBall (0 : Plane) d} {c : β → Drift}
    (ha : Measurable a) (hc : Measurable c) (x : Plane) :
    Measurable fun t => harnackRatio η (c t) d x (x + (a t : Plane)) := by
  have h := (hH.2.2.2 η d hη hd).2
  have hk : Measurable fun t => ((a t, x), c t) := (ha.prodMk measurable_const).prodMk hc
  have h1 := h.comp hk
  simp only [Function.comp_def] at h1
  exact h1

/-- Jensen's inequality for `Θ_d(x)`, for one realization. -/
theorem theta_rpow_le (hH : Density.HarnackRatio.Stmt) {η d q : ℝ} {x : Plane} (hη : 0 ≤ η)
    (hd : 0 < d) (hq : 4 ≤ q) (b : Drift) :
    ENNReal.ofReal (theta η b d x ^ q) ≤ ENNReal.ofReal (volume.real (ball x d))⁻¹ *
      ∫⁻ y in ball x d, ENNReal.ofReal (harnackRatio η b d x y ^ q) := by
  have hfin : IsFiniteMeasure (volume.restrict (ball x d)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hne : NeZero (volume.restrict (ball x d)) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero]; exact (measure_ball_pos _ _ hd).ne'⟩
  obtain ⟨C, hC⟩ := hH.2.1 (η * d)
  have h1 : ∀ᵐ y ∂volume.restrict (ball x d),
      1 ≤ harnackRatio η b d x y ∧ harnackRatio η b d x y ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hxy : dist x y ≤ d := by rw [dist_comm]; exact (mem_ball.1 hy).le
    exact ⟨(hH.1 η d b x y hη hd b.measurable_coe b.norm_value_le hxy).1,
      hC η d b x y hη hd le_rfl b.measurable_coe b.norm_value_le hxy⟩
  have hm : AEStronglyMeasurable (fun y => harnackRatio η b d x y)
      (volume.restrict (ball x d)) := by
    have h2 : Measurable fun y => harnackRatio η b d x (x + (clamp d hd.le x y : Plane)) :=
      measurable_ratio hH hη hd (a := clamp d hd.le x) (c := fun _ => b)
        (measurable_clamp d hd.le x) measurable_const x
    refine h2.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [clamp_eq hd.le hy]
  have hi : ∀ t : ℝ, 0 ≤ t →
      Integrable (fun y => harnackRatio η b d x y ^ t) (volume.restrict (ball x d)) := fun t ht =>
    Integrable.of_bound (hm.aemeasurable.pow_const t).aestronglyMeasurable (C ^ t)
      (h1.mono fun y hy => by
        have h0 : 0 ≤ harnackRatio η b d x y := zero_le_one.trans hy.1
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 t)]
        exact Real.rpow_le_rpow h0 hy.2 ht)
  have e4 : ∀ y, harnackRatio η b d x y ^ (4 : ℝ) = harnackRatio η b d x y ^ 4 := fun y => by
    exact_mod_cast Real.rpow_natCast _ 4
  have hpow : ∀ᵐ y ∂volume.restrict (ball x d),
      (harnackRatio η b d x y ^ 4) ^ (q / 4) = harnackRatio η b d x y ^ q := h1.mono fun y hy => by
    rw [← e4, ← Real.rpow_mul (zero_le_one.trans hy.1)]
    congr 1; ring
  have hJ := (convexOn_rpow (show (1 : ℝ) ≤ q / 4 by linarith)).map_average_le
    (μ := volume.restrict (ball x d)) (f := fun y => harnackRatio η b d x y ^ 4)
    (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
    (.of_forall fun y => (show (0 : ℝ) ≤ _ by positivity))
    (by simpa only [e4] using hi 4 (by norm_num))
    ((hi q (by linarith)).congr (hpow.mono fun y hy => hy.symm))
  have hA : 0 ≤ ⨍ y in ball x d, harnackRatio η b d x y ^ 4 := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (by positivity) (integral_nonneg fun y => by positivity)
  have e1 : theta η b d x ^ q = (⨍ y in ball x d, harnackRatio η b d x y ^ 4) ^ (q / 4) := by
    rw [theta, ← Real.rpow_mul hA]
    congr 1; ring
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal (hi q (by linarith))
    (h1.mono fun y hy => Real.rpow_nonneg (zero_le_one.trans hy.1) q),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hJ.trans (le_of_eq ?_))
  rw [average_congr hpow, setAverage_eq, smul_eq_mul]

/-- The moment of `Θ_d(x)` is at most the largest moment of `H_d(x,y)`. -/
theorem lintegral_theta_le (hH : Density.HarnackRatio.Stmt) {μ : Measure Drift} [SFinite μ]
    {η d q : ℝ} {x : Plane} {G : ℝ≥0∞} (hη : 0 ≤ η) (hd : 0 < d) (hq : 4 ≤ q)
    (hG : ∀ y, dist x y ≤ d →
      ∫⁻ b : Drift, ENNReal.ofReal (harnackRatio η b d x y ^ q) ∂μ ≤ G) :
    ∫⁻ b : Drift, ENNReal.ofReal (theta η b d x ^ q) ∂μ ≤ G := by
  obtain ⟨H, hHdef⟩ : ∃ H : Plane → Drift → ℝ≥0∞, H = fun y (b : Drift) => ENNReal.ofReal
    (harnackRatio η b d x (x + (clamp d hd.le x y : Plane)) ^ q) := ⟨_, rfl⟩
  have hm : Measurable (Function.uncurry H) := by
    have h1 : Measurable fun z : Plane × Drift => clamp d hd.le x z.1 :=
      (measurable_clamp d hd.le x).comp measurable_fst
    have h2 := ((measurable_ratio hH hη hd h1 measurable_snd x).pow_const q).ennreal_ofReal
    simp only [Function.uncurry_def, hHdef]
    exact h2
  have hV : 0 < volume.real (ball x d) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hd).ne' measure_ball_lt_top.ne
  calc _ ≤ ∫⁻ b : Drift, ENNReal.ofReal (volume.real (ball x d))⁻¹ *
        (∫⁻ y in ball x d, H y b) ∂μ := by
        refine lintegral_mono fun b => (theta_rpow_le hH hη hd hq b).trans (le_of_eq ?_)
        congr 1
        refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
        simp only [hHdef, clamp_eq hd.le hy]
    _ = ENNReal.ofReal (volume.real (ball x d))⁻¹ * ∫⁻ y in ball x d, ∫⁻ b, H y b ∂μ := by
        have hsw : Measurable (Function.uncurry fun (b : Drift) (y : Plane) => H y b) :=
          hm.comp measurable_swap
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hsw.aemeasurable]
    _ ≤ ENNReal.ofReal (volume.real (ball x d))⁻¹ * ∫⁻ _ in ball x d, G := by
        refine mul_le_mul' le_rfl (setLIntegral_mono measurable_const fun y hy => ?_)
        simp only [hHdef, clamp_eq hd.le hy]
        exact hG y (by rw [dist_comm]; exact (mem_ball.1 hy).le)
    _ = G := by
        rw [setLIntegral_const, mul_left_comm, ← ofReal_measureReal measure_ball_lt_top.ne,
          ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hV.ne', ENNReal.ofReal_one,
          mul_one]

end DensityDisk

open DensityDisk

theorem Density.ThetaMoments.proof_of (hO : Density.Oscillation.Stmt)
    (hH : Density.HarnackRatio.Stmt) (hT : Density.Theta.Stmt) : Density.ThetaMoments.Stmt := by
  intro μ _ Q hQ p hp
  obtain ⟨C, hC⟩ := hO μ Q hQ
  set q := max p 4 with hq
  have hq4 : 4 ≤ q := le_max_right _ _
  obtain ⟨P₀, h₀⟩ := hC q (by linarith)
  have h1 : UnderInduction μ Q P₀ fun _ _ η R => ∀ p ∈ Icc 1 q, ∀ r : ℝ, 0 < r →
      r ≤ max η⁻¹ (coupling η Q R ^ 5 * R) → ∀ x y : Plane, dist x y ≤ r →
        ∫⁻ b : Drift, ENNReal.ofReal (harnackRatio η b r x y ^ p) ∂μ ≤
          ENNReal.ofReal (C * coupling η Q r ^ (-(C * p ^ 2))) := h₀
  refine ⟨max (C * q ^ 2) 0 + 1, P₀, by positivity,
    ((h1.and (UnderInduction.of_eventually (P₀ := P₀) hQ.nondegenerate (eventually_absorb C
      (B := C * q ^ 2) (B' := max (C * q ^ 2) 0 + 1)
        (by linarith [le_max_left (C * q ^ 2) 0])))).mono (max_self _).le ?_)⟩
  rintro Cst P η R - hη hR ⟨k₁, k₂⟩ d hd hdR x
  refine (lintegral_mono fun b : Drift => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
    (hT.1 η d b x hη.le hd b.measurable_coe b.norm_value_le).1 (le_max_left p 4))).trans ?_
  exact lintegral_theta_le hH hη.le hd hq4 fun y hy =>
    (k₁ q ⟨by linarith, le_rfl⟩ d hd hdR x y hy).trans (ENNReal.ofReal_le_ofReal (k₂ d).2)

end PlanarDrift
