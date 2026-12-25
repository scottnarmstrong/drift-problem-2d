module

public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Statements.Residual.Comparison
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The bounds (a) of Step 1 of Lemma 11.10 for one realization, §11.5: if the norm
`Y` of `e^{-|y|/16} (ρ + 1 + |k| + |r𝐞|)(ry)` in `L^n` is bounded, then (11.15) and the bound
of `ρ_r` in `L⁴` hold. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.ResParams

/-- `(ρ + 1 + |k| + |r𝐞|)(ry)`. -/
@[expose] noncomputable def crudeF (η r : ℝ) (b : Plane → Plane) (y : Plane) : ℝ :=
  density η b r (r • y) + 1 + |stream η b r (r • y)| + ‖r • residual η b r (r • y)‖

/-- `Y^n`. -/
@[expose] noncomputable def crudeI (n : ℕ) (η r : ℝ) (b : Plane → Plane) : ℝ≥0∞ :=
  ∫⁻ y, (ENNReal.ofReal (Real.exp (-(‖y‖ / 16))) * ENNReal.ofReal (crudeF η r b y)) ^ n

variable {η r : ℝ} {b : Plane → Plane}

lemma density_nonneg' (η : ℝ) (b : Plane → Plane) (r : ℝ) (y : Plane) : 0 ≤ density η b r y :=
  ENNReal.toReal_nonneg

lemma one_le_crudeF (y : Plane) : 1 ≤ crudeF η r b y := by
  have h1 := density_nonneg' η b r (r • y)
  have h2 := abs_nonneg (stream η b r (r • y))
  have h3 := norm_nonneg (r • residual η b r (r • y))
  unfold crudeF
  linarith

/-- The norm of `F` on a set near `x`. -/
lemma crude_norm {n : ℕ} (hn : n ≠ 0) {Y : ℝ} (hF : Measurable (crudeF η r b))
    (h : crudeI n η r b ≤ ENNReal.ofReal Y ^ n) (x : Plane) {E : Set Plane}
    (hEm : MeasurableSet E) (hE : ∀ y ∈ E, ‖y‖ ≤ ‖x‖ + 1) :
    eLpNorm (crudeF η r b) n (volume.restrict E) ≤
      ENNReal.ofReal (Real.exp ((‖x‖ + 1) / 16) * Y) := by
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  have key : ∫⁻ y in E, ‖crudeF η r b y‖ₑ ^ n ≤
      (ENNReal.ofReal (Real.exp ((‖x‖ + 1) / 16)) * ENNReal.ofReal Y) ^ n := by
    have hpt : ∀ y ∈ E, ‖crudeF η r b y‖ₑ ^ n ≤
        ENNReal.ofReal (Real.exp ((‖x‖ + 1) / 16)) ^ n *
          (ENNReal.ofReal (Real.exp (-(‖y‖ / 16))) * ENNReal.ofReal (crudeF η r b y)) ^ n := by
      intro y hy
      rw [← mul_pow, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        Real.enorm_eq_ofReal (zero_le_one.trans (one_le_crudeF y))]
      gcongr
      refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_))
      linarith [hE y hy]
    have hm : Measurable fun y : Plane =>
        (ENNReal.ofReal (Real.exp (-(‖y‖ / 16))) * ENNReal.ofReal (crudeF η r b y)) ^ n := by
      fun_prop
    refine (setLIntegral_mono' hEm hpt).trans ?_
    rw [lintegral_const_mul _ hm, mul_pow]
    gcongr
    exact (setLIntegral_le_lintegral _ _).trans h
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hn' (ENNReal.natCast_ne_top n) hF.aestronglyMeasurable,
    ENNReal.toReal_natCast, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [ENNReal.rpow_natCast]
  refine (ENNReal.rpow_le_rpow key (by positivity)).trans_eq ?_
  rw [one_div, ENNReal.pow_rpow_inv_natCast hn]

lemma exp_shift_le (x : Plane) :
    Real.exp ((‖x‖ + 1) / 16) ≤ 2 * Real.exp (‖x‖ / 16) := by
  have h : Real.exp (1 / 16) ≤ 2 := by
    have h1 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 16) (by norm_num) (by norm_num)
    exact h1.trans (by norm_num)
  rw [add_div, Real.exp_add, mul_comm]
  gcongr

/-- The volume of the disk of radius `t ≤ 1`, to the power `1 - 1/2000`. -/
lemma volume_ball_rpow {t : ℝ} (ht : 0 < t) (x : Plane) :
    volume (Metric.ball x t) ^ (1 - 1 / 2000 : ℝ) ≤
      ENNReal.ofReal (4 * t ^ (2 - 1 / 1000 : ℝ)) := by
  have hv : volume (Metric.ball x t) = ENNReal.ofReal (t ^ 2 * Real.pi) := by
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow ht.le,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [hv, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (by positivity) Real.pi_pos.le, mul_comm, ← Real.rpow_natCast t 2,
    ← Real.rpow_mul ht.le]
  refine mul_le_mul ?_ (le_of_eq (by norm_num)) (by positivity) (by norm_num)
  refine le_trans ?_ Real.pi_le_four
  have := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi] : 1 ≤ Real.pi)
    (by norm_num : (1 - 1 / 2000 : ℝ) ≤ 1)
  rwa [Real.rpow_one] at this

/-- The integrand of (11.1) is at most `4 F / t` for `φ ∈ 𝒯_t(x)`. -/
lemma integrand_le {σ t : ℝ} {x y : Plane} {φ : Plane → Plane} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2)
    (ht : 0 < t) (ht1 : t ≤ 1) (hφ : IsTestAt t x φ) :
    |⟪rescale 0 r (r • residual η b r) y, φ y⟫ +
        σ * (rescale 0 r (density η b r) y - 1) * divergence φ y +
        rescale 0 r (stream η b r) y * curl φ y| ≤ 4 / t * crudeF η r b y := by
  have h0 : ‖φ y‖ ≤ 1 := by
    have := hφ.bound 0 (by norm_num) y
    rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
  have h1 : ‖fderiv ℝ φ y‖ ≤ 1 / t := by
    have := hφ.bound 1 (by norm_num) y
    rw [pow_one, norm_iteratedFDeriv_one] at this
    rw [le_div_iff₀ ht, mul_comm]
    exact this
  have hc : ∀ i j : Fin 2, |fderiv ℝ φ y (EuclideanSpace.single i 1) j| ≤ 1 / t := fun i j => by
    have h2 := PiLp.norm_apply_le (fderiv ℝ φ y (EuclideanSpace.single i 1)) j
    have h3 := (fderiv ℝ φ y).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    rw [PiLp.norm_single, norm_one, mul_one] at h3
    exact h2.trans (h3.trans h1)
  have hdiv : |divergence φ y| ≤ 2 / t := by
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ 1 / t + 1 / t := add_le_add (hc 0 0) (hc 1 1)
      _ = _ := by ring
  have hcurl : |curl φ y| ≤ 2 / t := by
    refine (abs_sub _ _).trans ?_
    calc _ ≤ 1 / t + 1 / t := add_le_add (hc 0 1) (hc 1 0)
      _ = _ := by ring
  have hρ := density_nonneg' η b r (r • y)
  have e1 : rescale 0 r (r • residual η b r) y = r • residual η b r (r • y) := by simp [rescale]
  have e2 : rescale 0 r (density η b r) y = density η b r (r • y) := by simp [rescale]
  have e3 : rescale 0 r (stream η b r) y = stream η b r (r • y) := by simp [rescale]
  rw [e1, e2, e3, crudeF]
  set v := r • residual η b r (r • y)
  set ρ := density η b r (r • y)
  set k := stream η b r (r • y)
  have a1 : |⟪v, φ y⟫| ≤ ‖v‖ * (1 / t) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h0.trans ?_)
      (norm_nonneg _))
    rw [le_div_iff₀ ht]; linarith
  have a2 : |σ * (ρ - 1) * divergence φ y| ≤ 2 * (ρ + 1) * (2 / t) := by
    rw [abs_mul, abs_mul]
    have hσ0 : |σ| ≤ 2 := by rw [abs_of_nonneg (by linarith [hσ.1])]; exact hσ.2
    have hρ1 : |ρ - 1| ≤ ρ + 1 := abs_le.2 ⟨by linarith, by linarith⟩
    gcongr
  have a3 : |k * curl φ y| ≤ |k| * (2 / t) := by
    rw [abs_mul]; gcongr
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add a1 a2) a3).trans ?_
  have hk := abs_nonneg k
  have hv := norm_nonneg v
  have e4 : ‖v‖ * (1 / t) + 2 * (ρ + 1) * (2 / t) + |k| * (2 / t) =
      (‖v‖ + 4 * (ρ + 1) + 2 * |k|) / t := by ring
  rw [e4, div_mul_eq_mul_div]
  gcongr
  linarith

/-- (11.15) and the bound in `L⁴`, from the bound of `Y`. -/
lemma crudeBounds_of_le {S : Scales} {b : Drift} {m : ℕ} (hm : m = 2000) (hη : 0 < S.η)
    (hr : 0 < S.r)
    (hg : 0 < S.g) (hσ : S.σ ∈ Icc (1 / 2 : ℝ) 2) (hFl : Residual.Flux.Stmt)
    (hρ : Continuous (density S.η b S.r)) (hF : Measurable (crudeF S.η S.r b))
    (h : crudeI m S.η S.r b ≤ ENNReal.ofReal (S.g ^ (-(S.P / 1000))) ^ m) :
    S.CrudeBounds 32 b := by
  subst hm
  set Y : ℝ := S.g ^ (-(S.P / 1000)) with hYdef
  have hY : 0 ≤ Y := Real.rpow_nonneg hg.le _
  have hnorm := fun x E hEm hE =>
    crude_norm (n := 2000) (by norm_num) hF h x (E := E) hEm hE
  constructor
  · intro j x φ hφ
    set t : ℝ := (1 / 2) ^ j with htdef
    have ht : 0 < t := by positivity
    have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hcs : HasCompactSupport φ :=
      Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
        (Metric.isBounded_ball.subset hφ.support)
    have heq := (hFl S.η S.r S.σ b 0 φ hη hr
      (hφ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)) hcs).2 S.r hr
    have hball : ∀ y ∈ Metric.ball x t, ‖y‖ ≤ ‖x‖ + 1 := fun y hy => by
      have h1 := norm_le_norm_add_norm_sub' y x
      have h2 : ‖y - x‖ < t := by rwa [Metric.mem_ball, dist_eq_norm] at hy
      linarith
    have hN := hnorm x (Metric.ball x t) measurableSet_ball hball
    -- Hölder
    have h1 : eLpNorm (crudeF S.η S.r b) 1 (volume.restrict (Metric.ball x t)) ≤
        ENNReal.ofReal (Real.exp ((‖x‖ + 1) / 16) * Y) *
          ENNReal.ofReal (4 * t ^ (2 - 1 / 1000 : ℝ)) := by
      have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := (2000 : ℕ))
        (μ := volume.restrict (Metric.ball x t)) (by norm_num) hF.aestronglyMeasurable
      rw [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_natCast,
        Nat.cast_ofNat, div_one] at this
      exact this.trans (mul_le_mul' hN (volume_ball_rpow ht x))
    have h2 : ‖S.rhs b φ‖ₑ ≤ ENNReal.ofReal (4 / t) *
        eLpNorm (crudeF S.η S.r b) 1 (volume.restrict (Metric.ball x t)) := by
      have e : S.rhs b φ = rhsPair S.η b S.r S.σ 0 S.r φ := rfl
      rw [e, heq]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable, ← lintegral_const_mul _ hF.enorm,
        ← lintegral_indicator measurableSet_ball]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ Metric.ball x t
      · rw [indicator_of_mem hy, Real.enorm_eq_ofReal_abs,
          Real.enorm_eq_ofReal (zero_le_one.trans (one_le_crudeF y)),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (integrand_le hσ ht ht1 hφ)
      · have hy' : y ∉ tsupport φ := fun h => hy (hφ.support h)
        have z1 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy'
        have z2 : fderiv ℝ φ y = 0 := fderiv_of_notMem_tsupport ℝ hy'
        simp [indicator_of_notMem hy, divergence, curl, z1, z2]
    have h3 := h2.trans (mul_le_mul_right h1 _)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    refine h3.trans ?_
    have e : t ^ (2 - 1 / 1000 : ℝ) = t * t ^ (1 - 1 / 1000 : ℝ) := by
      rw [show (2 - 1 / 1000 : ℝ) = 1 + (1 - 1 / 1000) by norm_num, Real.rpow_add ht,
        Real.rpow_one]
    calc 4 / t * (Real.exp ((‖x‖ + 1) / 16) * Y * (4 * t ^ (2 - 1 / 1000 : ℝ)))
        = 16 * Y * t ^ (1 - 1 / 1000 : ℝ) * Real.exp ((‖x‖ + 1) / 16) := by
          rw [e]; field_simp; ring
      _ ≤ 16 * Y * t ^ (1 - 1 / 1000 : ℝ) * (2 * Real.exp (‖x‖ / 16)) := by
          gcongr; exact exp_shift_le x
      _ = _ := by ring
  · intro x l hl hl1
    have hsq : ∀ y ∈ openSquare x l, ‖y‖ ≤ ‖x‖ + 1 := fun y hy => by
      have h1 := norm_le_norm_add_norm_sub' y x
      have h2 : ‖y - x‖ ≤ 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_one]
        have h3 : ∀ i, ‖(y - x) i‖ ^ 2 ≤ (1 / 2) ^ 2 := fun i => by
          have := (hy i).le
          simp only [PiLp.sub_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
        have := h3 0
        have := h3 1
        linarith
      linarith
    have hN := hnorm x (openSquare x l) (Norms.isOpen_openSquare x l).measurableSet hsq
    have hmap := Norms.map_squareMeasure (z := 0) x l hr
    rw [zero_add, mul_comm] at hmap
    have e : avgNorm 4 (S.r • x) (l * S.r) (density S.η b S.r) =
        eLpNorm (fun y => density S.η b S.r (S.r • y)) 4 (squareMeasure x l) := by
      rw [mul_comm, avgNorm, mul_comm, ← hmap,
        (Norms.aff 0 S.r hr.ne').measurableEmbedding.eLpNorm_map_measure]
      congr 1
      funext y
      simp [Norms.aff_apply]
    have hprob := Norms.isProbabilityMeasure_squareMeasure (z := x) hl
    have h1 : eLpNorm (fun y => density S.η b S.r (S.r • y)) 4 (squareMeasure x l) ≤
        eLpNorm (crudeF S.η S.r b) 4 (squareMeasure x l) := by
      refine eLpNorm_mono_real
        (hρ.comp (continuous_const_smul S.r)).aestronglyMeasurable fun y => ?_
      rw [Real.norm_of_nonneg (density_nonneg' _ _ _ _), crudeF]
      have h2 := abs_nonneg (stream S.η b S.r (S.r • y))
      have h3 := norm_nonneg (S.r • residual S.η b S.r (S.r • y))
      linarith
    have h2 : eLpNorm (crudeF S.η S.r b) 4 (squareMeasure x l) ≤
        eLpNorm (crudeF S.η S.r b) (2000 : ℕ) (squareMeasure x l) :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    have h3 : eLpNorm (crudeF S.η S.r b) (2000 : ℕ) (squareMeasure x l) ≤
        ENNReal.ofReal (l ^ (-(1 / 1000) : ℝ)) *
          ENNReal.ofReal (Real.exp ((‖x‖ + 1) / 16) * Y) := by
      rw [squareMeasure, eLpNorm_smul_measure_of_ne_top (ENNReal.natCast_ne_top _) _ _
        hF.aestronglyMeasurable, smul_eq_mul]
      refine mul_le_mul' (le_of_eq ?_) hN
      rw [Norms.volume_openSquare x hl.le, ← ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast,
        ENNReal.ofReal_rpow_of_pos (by positivity)]
      congr 1
      rw [← Real.rpow_natCast l 2, ← Real.rpow_neg hl.le, ← Real.rpow_mul hl.le]
      norm_num
    rw [e]
    refine (h1.trans (h2.trans h3)).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlp : 0 ≤ l ^ (-(1 / 1000) : ℝ) := Real.rpow_nonneg hl.le _
    calc l ^ (-(1 / 1000) : ℝ) * (Real.exp ((‖x‖ + 1) / 16) * Y)
        ≤ l ^ (-(1 / 1000) : ℝ) * (2 * Real.exp (‖x‖ / 16) * Y) := by
          gcongr; exact exp_shift_le x
      _ = 2 * (Y * l ^ (-(1 / 1000) : ℝ) * Real.exp (‖x‖ / 16)) := by ring
      _ ≤ 32 * (Y * l ^ (-(1 / 1000) : ℝ) * Real.exp (‖x‖ / 16)) := by
          gcongr; norm_num
      _ = _ := by ring

end PlanarDrift.ResParams
