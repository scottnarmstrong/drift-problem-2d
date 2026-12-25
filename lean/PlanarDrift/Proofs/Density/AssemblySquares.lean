module

public import PlanarDrift.Proofs.Density.AssemblyMoments
public import PlanarDrift.Proofs.Elliptic.CoarseBasic
public import PlanarDrift.Proofs.Elliptic.Restrict

/-! Assembly of Corollary 10.5 (§10.4) from Proposition 4.9, with the function
`Φ = ρ_r + ρ_r⁻¹ + |k_r| + |r 𝐞_r|`, which is `gaugeSize` below. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PlanarDrift

/-- `Φ = ρ_r + ρ_r⁻¹ + |k_r| + |r 𝐞_r|`, §10.4. -/
noncomputable def gaugeSize (η r : ℝ) (b : Plane → Plane) (y : Plane) : ℝ :=
  density η b r y + (density η b r y)⁻¹ + |stream η b r y| + ‖r • residual η b r y‖

lemma rpow_add_four_le {q : ℝ} (hq : 0 ≤ q) (a b c d : ℝ≥0∞) :
    (a + b + c + d) ^ q ≤ 4 ^ q * (a ^ q + b ^ q + c ^ q + d ^ q) := by
  set M := max (max a b) (max c d) with hM
  have ha : a ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hb : b ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hc : c ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hd : d ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h : a + b + c + d ≤ 4 * M := by
    calc a + b + c + d ≤ M + M + M + M := by gcongr
      _ = _ := by ring
  calc (a + b + c + d) ^ q ≤ (4 * M) ^ q := ENNReal.rpow_le_rpow h hq
    _ = 4 ^ q * M ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq
    _ ≤ _ := by
      gcongr
      have key : M = a ∨ M = b ∨ M = c ∨ M = d := by
        rcases max_choice (max a b) (max c d) with h1 | h1 <;>
        rcases max_choice a b with h2 | h2 <;> rcases max_choice c d with h3 | h3 <;>
        simp_all
      rcases key with h | h | h | h <;> rw [h]
      · exact le_add_right (le_add_right le_self_add)
      · exact le_add_right (le_add_right le_add_self)
      · exact le_add_right le_add_self
      · exact le_add_self

section

variable {η r : ℝ} {b : Plane → Plane} {y : Plane}

lemma gaugeSize_two_le (h : 0 < density η b r y) : 2 ≤ gaugeSize η r b y := by
  have h1 := two_mul_le_add_sq (√(density η b r y)) (√(density η b r y))⁻¹
  have h2 := Real.sqrt_pos.2 h
  rw [mul_assoc, mul_inv_cancel₀ h2.ne', inv_pow, Real.sq_sqrt h.le] at h1
  have := abs_nonneg (stream η b r y)
  have := norm_nonneg (r • residual η b r y)
  rw [gaugeSize]; linarith

/-- The moment of `Φ` at a point is at most a multiple of the four moments of p.moments. -/
lemma enorm_gaugeSize_rpow_le {M : ℝ} (hM : 0 ≤ M) (h : 0 < density η b r y) :
    ‖gaugeSize η r b y‖ₑ ^ M ≤ 4 ^ M * (ENNReal.ofReal (density η b r y ^ M) +
      ENNReal.ofReal (density η b r y ^ (-M)) + ENNReal.ofReal (|stream η b r y| ^ M) +
      ENNReal.ofReal (‖r • residual η b r y‖ ^ M)) := by
  have h0 : 0 ≤ gaugeSize η r b y := by linarith [gaugeSize_two_le h]
  have e : ‖gaugeSize η r b y‖ₑ = ENNReal.ofReal (density η b r y) +
      ENNReal.ofReal (density η b r y)⁻¹ + ENNReal.ofReal |stream η b r y| +
      ENNReal.ofReal ‖r • residual η b r y‖ := by
    rw [Real.enorm_eq_ofReal h0, gaugeSize, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add h.le (by positivity)]
  rw [e]
  refine (rpow_add_four_le hM _ _ _ _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg h.le hM, ENNReal.ofReal_rpow_of_nonneg (by positivity) hM,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hM,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hM, Real.inv_rpow h.le, Real.rpow_neg h.le]

/-- The integrand of (3.9) with constant competitors, §10.4. -/
lemma integrand_le (h : 0 < density η b r y) (p q : Plane) :
    density η b r y * ‖p‖ ^ 2 + (density η b r y)⁻¹ * ‖q + stream η b r y • rot p‖ ^ 2 ≤
      gaugeSize η r b y ^ 3 * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
  have h2 := gaugeSize_two_le h
  set ρ := density η b r y
  set k := stream η b r y
  set Φ := gaugeSize η r b y with hΦ
  have hi : 0 < ρ⁻¹ := inv_pos.2 h
  have he := norm_nonneg (r • residual η b r y)
  have hk := abs_nonneg k
  have hsum : ρ + ρ⁻¹ + |k| ≤ Φ := by rw [hΦ, gaugeSize]; linarith
  have h1 : ‖q + k • rot p‖ ^ 2 ≤ 2 * ‖q‖ ^ 2 + 2 * |k| ^ 2 * ‖p‖ ^ 2 := by
    have h3 : ‖q + k • rot p‖ ≤ ‖q‖ + |k| * ‖p‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Spaces.norm_rot, Real.norm_eq_abs]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg (‖q‖ - |k| * ‖p‖)]
  have hρ : ρ ≤ Φ := by linarith
  have hρ' : ρ⁻¹ ≤ Φ := by linarith
  have hk' : |k| ≤ Φ - ρ⁻¹ := by linarith
  have a₁ : 4 * Φ ≤ Φ ^ 3 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ Φ) (by nlinarith : 0 ≤ Φ ^ 2 - 4)]
  -- `27 a b² ≤ 4 (a + b)³`
  have a₂ : ρ⁻¹ * |k| ^ 2 ≤ 4 / 27 * Φ ^ 3 := by
    have h5 : |k| ^ 2 ≤ (Φ - ρ⁻¹) ^ 2 := pow_le_pow_left₀ hk hk' 2
    have h6 : ρ⁻¹ * |k| ^ 2 ≤ ρ⁻¹ * (Φ - ρ⁻¹) ^ 2 := by gcongr
    nlinarith [mul_nonneg (by nlinarith : 0 ≤ 4 * Φ - 3 * ρ⁻¹) (sq_nonneg (Φ - 3 * ρ⁻¹))]
  calc _ ≤ ρ * ‖p‖ ^ 2 + ρ⁻¹ * (2 * ‖q‖ ^ 2 + 2 * |k| ^ 2 * ‖p‖ ^ 2) := by gcongr
    _ = (ρ + 2 * (ρ⁻¹ * |k| ^ 2)) * ‖p‖ ^ 2 + 2 * ρ⁻¹ * ‖q‖ ^ 2 := by ring
    _ ≤ Φ ^ 3 * ‖p‖ ^ 2 + Φ ^ 3 * ‖q‖ ^ 2 := by
        gcongr <;> nlinarith
    _ = _ := by ring

end

/-! ### Norms of a continuous function in a square and in a subsquare -/

section

variable {x z : Plane} {S h : ℝ} {f : Plane → ℝ}

lemma integrable_squareMeasure (hf : Continuous f) (hS : 0 < S) (x : Plane) :
    Integrable f (squareMeasure x S) := by
  obtain ⟨R, hR⟩ := (Spaces.isBounded_openSquare x S).subset_closedBall 0
  have h1 : IntegrableOn f (openSquare x S) volume :=
    (hf.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set hR
  exact Integrable.smul_measure h1 (ENNReal.inv_ne_top.2 (Spaces.volume_openSquare_ne_zero _ hS))

lemma avgNorm_ne_top (hf : Continuous f) (hS : 0 < S) (x : Plane) (q : ℝ≥0∞) :
    avgNorm q x S f ≠ ∞ := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := x) hS
  obtain ⟨R, hR⟩ := (Spaces.isBounded_openSquare x S).subset_closedBall 0
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Plane) R).exists_bound_of_continuousOn
    hf.continuousOn
  have h1 := Norms.avgNorm_top_le (z := x) (l := S) (f := f) hf.aestronglyMeasurable
    fun y hy => hM y (hR hy)
  exact ((eLpNorm_le_eLpNorm_of_exponent_le le_top).trans h1).trans_lt ENNReal.ofReal_lt_top |>.ne

/-- The loss `h^{-2/M}` for a subsquare, §10.4. -/
lemma avgNorm_subsquare_le {M : ℝ} (hM : 0 < M) (hS : 0 < S) (hh : 0 < h)
    (hz : openSquare z (h * S) ⊆ openSquare x S) (f : Plane → ℝ) :
    avgNorm (ENNReal.ofReal M) z (h * S) f ≤
      ENNReal.ofReal (h ^ (-(2 / M))) * avgNorm (ENNReal.ofReal M) x S f := by
  refine (eLpNorm_mono_measure f (Norms.squareMeasure_le hS (by positivity) hz)).trans ?_
  refine (eLpNorm_smul_measure_le _ f _ _).trans (le_of_eq ?_)
  rw [smul_eq_mul, avgNorm, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hM.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 2
  rw [show S / (h * S) = h⁻¹ by field_simp, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    Real.inv_rpow hh.le, ← Real.rpow_neg hh.le]
  congr 1

/-- The average of `Φ³` is at most the power of the norm of `L^M`, `M ≥ 3`. -/
lemma average_pow_three_le {M : ℝ} (hM : 3 ≤ M) (hS : 0 < S) (hf : Continuous f)
    (h0 : ∀ y, 0 ≤ f y) :
    ⨍ y in openSquare x S, f y ^ 3 ≤ (avgNorm (ENNReal.ofReal M) x S f).toReal ^ 3 := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := x) hS
  have h1 : avgNorm (ENNReal.ofReal 3) x S f ≤ avgNorm (ENNReal.ofReal M) x S f :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hM)
  have h2 := avgNorm_rpow (q := 3) (by norm_num) (z := x) (l := S) hf.aestronglyMeasurable
  rw [Norms.setAverage_eq_integral, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun y => pow_nonneg (h0 y) 3) (hf.pow 3).aestronglyMeasurable,
    ← ENNReal.toReal_pow]
  refine ENNReal.toReal_mono (ENNReal.pow_ne_top (avgNorm_ne_top hf hS x _)) ?_
  calc _ = avgNorm (ENNReal.ofReal 3) x S f ^ (3 : ℝ) := by
        rw [h2]
        refine lintegral_congr fun y => ?_
        rw [Real.enorm_eq_ofReal (h0 y), ENNReal.ofReal_pow (h0 y)]
        exact_mod_cast rfl
    _ = avgNorm (ENNReal.ofReal 3) x S f ^ 3 := by exact_mod_cast rfl
    _ ≤ _ := by gcongr

end

/-- The two bounds in a subsquare, §10.4, for one realization: `Φ` is continuous, and the
number `Y` is the third power of the norm of `Φ` in `L^M(V)`, with `M ≥ 6` and `6/M ≤ ε`. -/
lemma squares_le {η r M ε S h : ℝ} {b : Plane → Plane} {x z : Plane} (hM : 6 ≤ M)
    (hε : 6 / M ≤ ε) (hS : 0 < S) (hh : h ∈ Ioc (0 : ℝ) 1) (hρ : ∀ y, 0 < density η b r y)
    (hc₁ : Continuous (density η b r)) (hc₂ : Continuous (residual η b r))
    (hc₃ : Continuous (stream η b r)) (hz : openSquare z (h * S) ⊆ openSquare x S) :
    (∀ q q' : Plane, coarseForm (openSquare z (h * S)) (density η b r) (stream η b r) q q' ≤
      h ^ (-ε) * (avgNorm (ENNReal.ofReal M) x S (gaugeSize η r b)).toReal ^ 3 *
        (‖q‖ ^ 2 + ‖q'‖ ^ 2)) ∧
    avgNorm 4 z (h * S) (gaugeSize η r b) ≤ ENNReal.ofReal
      (h ^ (-ε) * (avgNorm (ENNReal.ofReal M) x S (gaugeSize η r b)).toReal ^ 3) := by
  obtain ⟨h0, h1⟩ := hh
  have hl : 0 < h * S := by positivity
  have hM0 : 0 < M := by linarith
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have := Norms.isProbabilityMeasure_squareMeasure (z := x) hS
  have hci : Continuous fun y => (density η b r y)⁻¹ := hc₁.inv₀ fun y => (hρ y).ne'
  have hΦ : Continuous (gaugeSize η r b) :=
    ((hc₁.add hci).add hc₃.abs).add (hc₂.const_smul r).norm
  have hΦ2 : ∀ y, 2 ≤ gaugeSize η r b y := fun y => gaugeSize_two_le (hρ y)
  have hΦ0 : ∀ y, 0 ≤ gaugeSize η r b y := fun y => by linarith [hΦ2 y]
  have hsub := avgNorm_subsquare_le hM0 hS h0 hz (gaugeSize η r b)
  have hfin := avgNorm_ne_top hΦ hS x (ENNReal.ofReal M)
  have hfin' := avgNorm_ne_top hΦ hl z (ENNReal.ofReal M)
  have hsub' : (avgNorm (ENNReal.ofReal M) z (h * S) (gaugeSize η r b)).toReal ≤
      h ^ (-(2 / M)) * (avgNorm (ENNReal.ofReal M) x S (gaugeSize η r b)).toReal := by
    have := ENNReal.toReal_mono (by finiteness) hsub
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  -- the norm in `V` is at least one
  have hone : 1 ≤ (avgNorm (ENNReal.ofReal M) x S (gaugeSize η r b)).toReal := by
    have h3 : (1 : ℝ≥0∞) ≤ avgNorm (ENNReal.ofReal M) x S (gaugeSize η r b) := by
      calc (1 : ℝ≥0∞) = avgNorm (ENNReal.ofReal M) x S (fun _ => (1 : ℝ)) := by
            rw [avgNorm, eLpNorm_const _ (by simpa using hM0) (IsProbabilityMeasure.ne_zero _)]
            simp
        _ ≤ _ := eLpNorm_mono_real aestronglyMeasurable_const fun y => by
            rw [norm_one]; linarith [hΦ2 y]
    simpa using ENNReal.toReal_mono hfin h3
  set N := (avgNorm (ENNReal.ofReal M) x S (gaugeSize η r b)).toReal with hN
  have hpow : (h ^ (-(2 / M))) ^ 3 ≤ h ^ (-ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    refine Real.rpow_le_rpow_of_exponent_ge h0 h1 ?_
    have : -(2 / M) * ((3 : ℕ) : ℝ) = -(6 / M) := by push_cast; ring
    rw [this]; linarith
  have hh1 : 1 ≤ h ^ (-(2 / M)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1 (by simp; positivity)
  constructor
  · intro q q'
    have hc₄ : Continuous fun y => density η b r y * ‖q‖ ^ 2 +
        (density η b r y)⁻¹ * ‖q' + stream η b r y • rot q‖ ^ 2 :=
      (hc₁.mul_const _).add
        (hci.mul ((continuous_const.add (hc₃.smul continuous_const)).norm.pow 2))
    calc _ ≤ ⨍ y in openSquare z (h * S), (density η b r y * ‖q‖ ^ 2 +
          (density η b r y)⁻¹ * ‖q' + stream η b r y • rot q‖ ^ 2) :=
          Coarse.coarseForm_le (ae_of_all _ fun y => (hρ y).le) _ _ _
      _ ≤ ⨍ y in openSquare z (h * S), gaugeSize η r b y ^ 3 * (‖q‖ ^ 2 + ‖q'‖ ^ 2) := by
          rw [Norms.setAverage_eq_integral, Norms.setAverage_eq_integral]
          exact integral_mono (integrable_squareMeasure hc₄ hl z)
            (integrable_squareMeasure ((hΦ.pow 3).mul_const _) hl z)
            fun y => integrand_le (hρ y) q q'
      _ = (⨍ y in openSquare z (h * S), gaugeSize η r b y ^ 3) * (‖q‖ ^ 2 + ‖q'‖ ^ 2) := by
          rw [Norms.setAverage_eq_integral, Norms.setAverage_eq_integral, integral_mul_const]
      _ ≤ (h ^ (-(2 / M)) * N) ^ 3 * (‖q‖ ^ 2 + ‖q'‖ ^ 2) := by
          gcongr
          exact (average_pow_three_le (M := M) (by linarith) hl hΦ hΦ0).trans (by gcongr)
      _ ≤ _ := by
          rw [mul_pow]
          gcongr
  · calc _ ≤ avgNorm (ENNReal.ofReal M) z (h * S) (gaugeSize η r b) := by
          refine eLpNorm_le_eLpNorm_of_exponent_le ?_
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (avgNorm (ENNReal.ofReal M) z (h * S) (gaugeSize η r b)).toReal :=
          (ENNReal.ofReal_toReal hfin').symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (hsub'.trans ?_)
          refine mul_le_mul ?_ (le_self_pow₀ hone (by norm_num)) (by positivity) (by positivity)
          exact (le_self_pow₀ hh1 (by norm_num)).trans hpow

/-- The value at the centre is at most the Hölder norm. -/
lemma enorm_smul_residual_le {η r : ℝ} (hr : 0 < r) (y : Plane) (b : Drift) :
    ‖r • residual η b r y‖ₑ ≤ residualNorm η r y b := by
  have hy : y ∈ openSquare y r := fun i => by simpa using half_pos hr
  refine le_trans ?_ (le_self_add (a := ⨆ u ∈ openSquare y r, ‖r • residual η b r u‖ₑ))
  exact le_iSup₂ (f := fun u (_ : u ∈ openSquare y r) => ‖r • residual η b r u‖ₑ) y hy

/-- The moment of `Φ` at a point, from p.moments. -/
lemma lintegral_gaugeSize_le {μ : Measure Drift} {η r M : ℝ} {G : ℝ≥0∞} (hM : 0 ≤ M) (hr : 0 < r)
    (y : Plane) (hρ : ∀ b : Drift, 0 < density η b r y)
    (h : ∫⁻ b : Drift, (ENNReal.ofReal (density η b r y ^ M) +
      ENNReal.ofReal (density η b r y ^ (-M)) + ENNReal.ofReal (|stream η b r y| ^ M) +
      residualNorm η r y b ^ M) ∂μ ≤ G) :
    ∫⁻ b : Drift, ‖gaugeSize η r b y‖ₑ ^ M ∂μ ≤ 4 ^ M * G := by
  calc _ ≤ ∫⁻ b : Drift, 4 ^ M * (ENNReal.ofReal (density η b r y ^ M) +
        ENNReal.ofReal (density η b r y ^ (-M)) + ENNReal.ofReal (|stream η b r y| ^ M) +
        residualNorm η r y b ^ M) ∂μ := by
        refine lintegral_mono fun b => (enorm_gaugeSize_rpow_le hM (hρ b)).trans ?_
        gcongr
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hM, ofReal_norm]
        exact ENNReal.rpow_le_rpow (enorm_smul_residual_le hr y b) hM
    _ = 4 ^ M * _ := lintegral_const_mul' _ _ (by finiteness)
    _ ≤ _ := by gcongr

/-- The moment of `Y`, §10.4, for a continuous family `Φ`. -/
lemma lintegral_norm_pow_le {μ : Measure Drift} [IsProbabilityMeasure μ] {M p S : ℝ} {x : Plane}
    {Φ : Drift → Plane → ℝ} {K : ℝ≥0∞} (hp : 0 ≤ p) (hM : 0 < M) (hMp : 3 * p ≤ M) (hS : 0 < S)
    (hΦ : Continuous fun q : Drift × Plane => Φ q.1 q.2)
    (h : ∀ y, ∫⁻ b, ‖Φ b y‖ₑ ^ M ∂μ ≤ K) :
    ∫⁻ b, ENNReal.ofReal (((avgNorm (ENNReal.ofReal M) x S (Φ b)).toReal ^ 3) ^ p) ∂μ ≤ 1 + K := by
  calc _ ≤ ∫⁻ b, (1 + avgNorm (ENNReal.ofReal M) x S (Φ b) ^ M) ∂μ := by
        refine lintegral_mono fun b => ?_
        have hfin : avgNorm (ENNReal.ofReal M) x S (Φ b) ≠ ∞ :=
          avgNorm_ne_top (hΦ.comp (Continuous.prodMk_right b)) hS x _
        refine le_trans (le_of_eq ?_) (rpow_le_one_add_rpow (p := 3 * p) (by linarith) hMp _)
        rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal hfin]
        norm_num
    _ ≤ _ := by
        rw [lintegral_add_left measurable_const]
        simp only [lintegral_const, measure_univ, mul_one]
        gcongr
        exact lintegral_avgNorm_rpow_le hM hS x hΦ h

lemma measurable_avgNorm {M S : ℝ} {x : Plane} {Φ : Drift → Plane → ℝ} (hM : 0 < M) (hS : 0 < S)
    (hΦ : Continuous fun q : Drift × Plane => Φ q.1 q.2) :
    Measurable fun b => avgNorm (ENNReal.ofReal M) x S (Φ b) := by
  have h1 := (measurable_avgNorm_rpow hM hS x hΦ).pow_const M⁻¹
  simpa only [← ENNReal.rpow_mul, mul_inv_cancel₀ hM.ne', ENNReal.rpow_one] using h1

lemma continuous_right {X : Type*} [TopologicalSpace X] {F : Drift → Plane → X}
    (h : Continuous fun q : Drift × Plane => F q.1 q.2) (b : Drift) : Continuous (F b) :=
  h.comp (Continuous.prodMk_right b)

lemma continuous_gaugeSize (hC : Model.Continuous.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r)
    (hρ : ∀ (b : Drift) y, 0 < density η b r y) :
    Continuous fun q : Drift × Plane => gaugeSize η r q.1 q.2 := by
  obtain ⟨c₁, c₂, c₃, -⟩ := hC η r hη hr
  exact ((c₁.add (c₁.inv₀ fun q => (hρ q.1 q.2).ne')).add c₃.abs).add (c₂.const_smul r).norm

/-- The variable `Y` for one length and one square, with a bound `G` for the moments in p.moments.
-/
lemma exists_squares (hC : Model.Continuous.Stmt) {μ : Measure Drift} [IsProbabilityMeasure μ]
    {η r M p ε S : ℝ} {G : ℝ≥0∞} (x : Plane) (hη : 0 ≤ η) (hr : 0 < r) (hp : 0 ≤ p) (hM : 6 ≤ M)
    (hMp : 3 * p ≤ M) (hMε : 6 / M ≤ ε) (hS : 0 < S) (hρ : ∀ (b : Drift) y, 0 < density η b r y)
    (h : ∀ y : Plane, ∫⁻ b : Drift, (ENNReal.ofReal (density η b r y ^ M) +
      ENNReal.ofReal (density η b r y ^ (-M)) + ENNReal.ofReal (|stream η b r y| ^ M) +
      residualNorm η r y b ^ M) ∂μ ≤ G) :
    ∃ Y : Drift → ℝ, Measurable Y ∧ (∀ b, 0 ≤ Y b) ∧
      ∫⁻ b, ENNReal.ofReal (Y b ^ p) ∂μ ≤ 1 + 4 ^ M * G ∧
      ∀ (b : Drift), ∀ h ∈ Ioc (0 : ℝ) 1, ∀ z : Plane, openSquare z (h * S) ⊆ openSquare x S →
        (∀ q q' : Plane,
          coarseForm (openSquare z (h * S)) (density η b r) (stream η b r) q q' ≤
            h ^ (-ε) * Y b * (‖q‖ ^ 2 + ‖q'‖ ^ 2)) ∧
        avgNorm 4 z (h * S) (gaugeSize η r b) ≤ ENNReal.ofReal (h ^ (-ε) * Y b) := by
  have hM0 : 0 < M := by linarith
  have hΦ := continuous_gaugeSize hC hη hr hρ
  obtain ⟨c₁, c₂, c₃, -⟩ := hC η r hη hr
  refine ⟨fun b => (avgNorm (ENNReal.ofReal M) x S (gaugeSize η r b)).toReal ^ 3,
    (measurable_avgNorm hM0 hS hΦ).ennreal_toReal.pow_const 3, fun b => by positivity, ?_, ?_⟩
  · exact lintegral_norm_pow_le hp hM0 hMp hS hΦ fun y =>
      lintegral_gaugeSize_le hM0.le hr y (fun b => hρ b y) (h y)
  · intro b h hh z hz
    exact squares_le hM hMε hS hh (hρ b)
      (continuous_right (F := fun b : Drift => density η b r) c₁ b)
      (continuous_right (F := fun b : Drift => residual η b r) c₂ b)
      (continuous_right (F := fun b : Drift => stream η b r) c₃ b) hz

/-- Corollary 10.5, §10.4. -/
theorem Density.Squares.proof_of (hM : Density.Moments.Stmt) (hC : Model.Continuous.Stmt)
    (hD : Gauge.Density.Stmt) : Density.Squares.Stmt := by
  intro μ _ Q hQ p ε hp hε
  obtain ⟨M, hM6, hMp, hMε⟩ : ∃ M : ℝ, 6 ≤ M ∧ 3 * p ≤ M ∧ 6 / M ≤ ε := by
    refine ⟨max (max 6 (3 * p)) (6 / ε), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), ?_⟩
    have h1 : 6 / ε ≤ max (max 6 (3 * p)) (6 / ε) := le_max_right _ _
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h1)]
    rwa [div_le_iff₀ hε, mul_comm] at h1
  have hM0 : 0 < M := by linarith
  obtain ⟨B, P₀, hB, h⟩ := hM μ Q hQ M (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0∞, K = 1 + 4 ^ M := ⟨_, rfl⟩
  have hKtop : K ≠ ∞ := by rw [hK]; finiteness
  have h' : UnderInduction μ Q P₀ fun _ _ η R => ∀ r ∈ Icc 1 (2 * R), ∀ x z : Plane,
      ∫⁻ b : Drift, (ENNReal.ofReal (density η b r x ^ M) +
          ENNReal.ofReal (density η b r x ^ (-M)) + ENNReal.ofReal (|stream η b r x| ^ M) +
          residualNorm η r z b ^ M) ∂μ ≤ ENNReal.ofReal (coupling η Q r ^ (-B)) := h
  have hs := UnderInduction.of_eventually (μ := μ) (P₀ := 0) hQ.nondegenerate
    ((eventually_absorb K.toReal (lt_add_one B)).and (eventually_le one_pos))
  refine ⟨B + 1, _, by linarith, (h'.and hs).mono le_rfl ?_⟩
  rintro Cst P η R - hη hR ⟨k₁, k₂⟩ r hr x S hS
  have hr0 : 0 < r := by linarith [hr.1]
  obtain ⟨hg0, hgD, hg1⟩ := k₂ r
  have hρ : ∀ (b : Drift) y, 0 < density η b r y := fun b y => by
    obtain ⟨C, hC1, hC2⟩ := hD (η * r)
    have := (hC2 η r b hη.le hr0 le_rfl b.measurable_coe b.norm_value_le).2.1 y
    exact (inv_pos.2 (by linarith)).trans_le this.1
  obtain ⟨Y, hY, hY0, hYm, hYs⟩ := exists_squares hC x hη.le hr0 (by linarith) hM6 hMp hMε hS hρ
    fun y => k₁ r hr y y
  refine ⟨Y, hY, hY0, hYm.trans (le_trans ?_ (ENNReal.ofReal_le_ofReal hgD)), hYs⟩
  have hone := ofReal_rpow_neg_mono hg0 hg1 hB.le
  rw [neg_zero, Real.rpow_zero, ENNReal.ofReal_one] at hone
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKtop, hK, add_mul, one_mul]
  gcongr

end PlanarDrift
