module

public import PlanarDrift.Proofs.Density.Octave.Local
public import PlanarDrift.Proofs.Density.Octave.Smeared

/-! The decay of `γ = smearedCov μ η ℓ`, §9.1: `|γ| ≤ C C_* g_ℓ ℓ⁻⁴` by clause (R), and
`|γ(z)| ≤ C ℓ⁻⁴ e^{-c|z|/ℓ}` for `|z| ≥ 16 ℓ` by (9.7) and independence. So the moments of
order `k` of `|γ|` are at most `C C_* g_ℓ (log g_ℓ⁻¹)^{k+2} ℓ^{k-2}`. -/

public section

open MeasureTheory Set Metric ProbabilityTheory Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensOctave

/-! ### Covariances -/

lemma integral_sq_le_of_eLpNorm {μ : Measure Drift} {X : Drift → ℝ} (hX : MemLp X 2 μ) {a : ℝ}
    (ha : 0 ≤ a) (h : eLpNorm X 2 μ ≤ ENNReal.ofReal a) : ∫ b, X b ^ 2 ∂μ ≤ a ^ 2 := by
  have h1 := ofReal_integral_eq_lintegral_ofReal hX.integrable_sq (.of_forall fun b => sq_nonneg _)
  rw [lintegral_sq_eq_eLpNorm hX.aestronglyMeasurable] at h1
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  rw [h1, ENNReal.ofReal_pow ha]
  gcongr

lemma abs_cov_le_mul {μ : Measure Drift} [IsProbabilityMeasure μ] {X Y : Drift → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (h1 : eLpNorm X 2 μ ≤ ENNReal.ofReal a) (h2 : eLpNorm Y 2 μ ≤ ENNReal.ofReal d) :
    |cov[X, Y; μ]| ≤ a * d := by
  set m := ∫ b, X b ∂μ
  set n := ∫ b, Y b ∂μ
  have i1 : Integrable (fun b => (X b - m) ^ 2) μ := (hX.sub (memLp_const m)).integrable_sq
  have i2 : Integrable (fun b => (Y b - n) ^ 2) μ := (hY.sub (memLp_const n)).integrable_sq
  have v1 : ∫ b, (X b - m) ^ 2 ∂μ ≤ a ^ 2 := by
    rw [← variance_eq_integral hX.aestronglyMeasurable.aemeasurable]
    exact (variance_le_expectation_sq hX.aestronglyMeasurable).trans
      (integral_sq_le_of_eLpNorm hX ha.le h1)
  have v2 : ∫ b, (Y b - n) ^ 2 ∂μ ≤ d ^ 2 := by
    rw [← variance_eq_integral hY.aestronglyMeasurable.aemeasurable]
    exact (variance_le_expectation_sq hY.aestronglyMeasurable).trans
      (integral_sq_le_of_eLpNorm hY hd.le h2)
  have h3 : |cov[X, Y; μ]| ≤
      ∫ b, (d / (2 * a) * (X b - m) ^ 2 + a / (2 * d) * (Y b - n) ^ 2) ∂μ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((i1.const_mul _).add (i2.const_mul _))
      (.of_forall fun b => ?_)
    rw [Real.norm_eq_abs, abs_mul, ← sq_abs (X b - m), ← sq_abs (Y b - n)]
    set x := |X b - m|
    set y := |Y b - n|
    have e : d / (2 * a) * x ^ 2 + a / (2 * d) * y ^ 2 - x * y =
        (d * x - a * y) ^ 2 / (2 * a * d) := by
      field_simp
      ring
    have : 0 ≤ (d * x - a * y) ^ 2 / (2 * a * d) := by positivity
    linarith
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at h3
  calc _ ≤ _ := h3
    _ ≤ d / (2 * a) * a ^ 2 + a / (2 * d) * d ^ 2 := by gcongr
    _ = _ := by field_simp; ring

/-! ### Bounds of `γ` -/

lemma lintegral_enorm_le_of_ball {G : Plane → Plane} {A ρ : ℝ} (hρ : 0 ≤ ρ) (y : Plane)
    (h0 : ∀ x, ρ < ‖x - y‖ → G x = 0) (hA : ∀ x, ‖G x‖ ≤ A) :
    ∫⁻ x, ‖G x‖ₑ ≤ ENNReal.ofReal (A * (Real.pi * ρ ^ 2)) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  calc _ ≤ ∫⁻ x, (closedBall y ρ).indicator (fun _ => ENNReal.ofReal A) x :=
        lintegral_mono fun x => by
          by_cases hx : x ∈ closedBall y ρ
          · rw [indicator_of_mem hx, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hA x)
          · rw [h0 x (by rwa [mem_closedBall, not_le, dist_eq_norm] at hx)]
            simp
    _ = _ := by
        rw [lintegral_indicator_const measurableSet_closedBall, ENNReal.ofReal_mul hA0,
          ← volume_real_closedBall y hρ, measureReal_def,
          ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

/-- The two bounds of `γ`, §9.1. -/
lemma exists_decay (hK : Density.Kill.Stmt) (hR : Density.Ring.Stmt) (hC : Model.Continuous.Stmt)
    (μ : Measure Drift) [IsProbabilityMeasure μ] {Q : ℝ} (hμ : IsDriftLaw μ Q) :
    ∃ C c P₀ : ℝ, 0 ≤ C ∧ 0 < c ∧ UnderInduction μ Q P₀ fun Cst _ η R => ∀ ℓ ∈ Icc 1 R,
      (∀ z, |smearedCov μ η ℓ z| ≤ C * Cst * coupling η Q ℓ / ℓ ^ 4) ∧
      ∀ z, 16 * ℓ ≤ ‖z‖ → |smearedCov μ η ℓ z| ≤ C / ℓ ^ 4 * Real.exp (-(c * (‖z‖ / ℓ))) := by
  have hQ := hμ.nondegenerate
  obtain ⟨C, c, P₀, hC0, hc, h1⟩ := exists_localized hK μ hμ
  obtain ⟨B, hB, hb⟩ := exists_bumps hR
  have hB0 : 0 < B := by linarith
  have h2 : UnderInduction μ Q P₀ fun Cst _ η _ => ∀ r, Cst * coupling η Q r ≤ 1 :=
    underInduction_eventually (p := fun Cst _ g => Cst * g ≤ 1) hQ fun Cst _ _ => by
      simpa using eventually_const_mul_rpow_le Cst one_pos one_pos
  set N := Real.pi * B with hN
  set E := 2 * (C + 1) * B with hE
  have hp := Real.pi_pos
  have hN0 : 0 < N := by positivity
  have hE0 : 0 < E := by positivity
  refine ⟨N ^ 2 + E * (2 * N + E), c / 16, max P₀ (max P₀ P₀), by positivity, by positivity,
    (h1.and (underInduction_self.and h2)).mono le_rfl ?_⟩
  intro Cst P η R _ hη hR1 ⟨hX, ⟨hCst, _, hI⟩, hg⟩ ℓ hℓ
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ.1
  have hg0 := coupling_pos hη hQ ℓ
  replace hg := hg ℓ
  set g := coupling η Q ℓ
  have hCg : 0 < Cst * g := by positivity
  obtain ⟨-, b2⟩ := hb ℓ hℓ0
  have hψ := b2.test
  -- the norm of `Υ(y)`
  have hG (y : Plane) : Continuous fun x => ∇ (ringDensity ℓ) (y - x) :=
    b2.continuous_grad.comp (continuous_const.sub continuous_id)
  have hGl (y : Plane) : ∫⁻ x, ‖∇ (ringDensity ℓ) (y - x)‖ₑ ≤
      ENNReal.ofReal (B / ℓ ^ 3 * (Real.pi * ℓ ^ 2)) :=
    lintegral_enorm_le_of_ball hℓ0.le y (fun x hx => b2.grad_zero_of _ (by rwa [norm_sub_rev]))
      fun x => b2.grad_le _
  have hGi (y : Plane) : Integrable fun x => ∇ (ringDensity ℓ) (y - x) :=
    ⟨(hG y).aestronglyMeasurable, (hGl y).trans_lt ENNReal.ofReal_lt_top⟩
  have hL (y : Plane) : MemLp (fun b : Drift => smearedDivergence η b ℓ y) 2 μ :=
    memLp_pairing hC hη.le hℓ0 (hI ℓ hℓ) (hG y) (hGi y)
  have hn (y : Plane) : eLpNorm (fun b : Drift => smearedDivergence η b ℓ y) 2 μ ≤
      ENNReal.ofReal (√(Cst * g) * (N / ℓ ^ 2)) := by
    refine (eLpNorm_pairing_le hC hη.le hℓ0 (hI ℓ hℓ) (hG y)).trans ?_
    refine (mul_le_mul_right (hGl y) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    change √(Cst * g) / ℓ * _ = _
    rw [hN]; field_simp
  have hsq : √(Cst * g) ≤ 1 := by exact Real.sqrt_le_one.2 hg
  have hn1 (y : Plane) : eLpNorm (fun b : Drift => smearedDivergence η b ℓ y) 2 μ ≤
      ENNReal.ofReal (N / ℓ ^ 2) :=
    (hn y).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) hsq))
  rw [smearedCov_eq_avgCov]
  refine ⟨fun z => abs_avgCov_le fun y => ?_, fun z hz => abs_avgCov_le fun y => ?_⟩
  · refine (abs_cov_le_mul (hL y) (hL (y + z)) (by positivity) (by positivity) (hn y)
      (hn (y + z))).trans ?_
    calc _ = N ^ 2 * (√(Cst * g) ^ 2) / ℓ ^ 4 := by field_simp
      _ = N ^ 2 * Cst * g / ℓ ^ 4 := by rw [Real.sq_sqrt hCg.le]; ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  -- the localized variables
  set n := ‖z‖ / (16 * ℓ) with hnn
  have hn1' : 1 ≤ n := by rw [hnn, one_le_div (by positivity)]; exact hz
  have hz' : ‖z‖ = 16 * n * ℓ := by rw [hnn]; field_simp
  have loc (y : Plane) : ∃ Z' : Drift → ℝ, Measurable[Drift.sigma (ball y (‖z‖ / 2 - 1 / 2))] Z' ∧
      eLpNorm (fun b : Drift => smearedDivergence η b ℓ y - Z' b) 2 μ ≤
        ENNReal.ofReal (E / ℓ ^ 2 * Real.exp (-(c * n))) := by
    have hgr (x : Plane) : ∇ (fun x => ringDensity ℓ (y - x)) x = -∇ (ringDensity ℓ) (y - x) :=
      gradient_comp_const_sub hψ.differentiable y x
    obtain ⟨Z, hZ, hZ2⟩ := hX ℓ ⟨hℓ.1, by linarith [hℓ.2]⟩ n hn1' (fun x => ringDensity ℓ (y - x))
      (B / ℓ ^ 2) ℓ y (closedBall y ℓ) (ball y (‖z‖ / 2 - 1 / 2)) (b2.isTest_comp_const_sub y)
      (by positivity) (fun x => by simpa using b2.abs_le (y - x)) hℓ0.le isClosed_closedBall
      (fun x hx => by
        by_contra h
        rw [mem_closedBall, not_le, dist_eq_norm, norm_sub_rev] at h
        exact hx (by rw [hgr, b2.grad_zero_of _ h, neg_zero])) subset_rfl isOpen_ball
      (fun x hx w hw => by
        rw [mem_ball] at hw ⊢
        have h3 := dist_triangle w x y
        have h4 := mem_closedBall.1 hx
        have h5 := hℓ.1
        nlinarith)
    refine ⟨fun b => -Z b, hZ.neg, ?_⟩
    have e (b : Drift) : smearedDivergence η b ℓ y - -Z b = -((∫ x, ⟪residual η b ℓ x,
        ∇ (fun x => ringDensity ℓ (y - x)) x⟫) - Z b) := by
      simp only [hgr, inner_neg_right, integral_neg, smearedDivergence]
      ring
    simp only [e]
    refine (eLpNorm_neg (fun b : Drift => (∫ x, ⟪residual η b ℓ x,
        ∇ (fun x => ringDensity ℓ (y - x)) x⟫) - Z b) 2 μ).le.trans
      (hZ2.trans (ENNReal.ofReal_le_ofReal ?_))
    calc _ = 2 * C * B / ℓ ^ 2 * Real.exp (-(c * n)) := by field_simp; ring
      _ ≤ _ := by rw [hE]; gcongr; linarith
  obtain ⟨X', hX', hX2⟩ := loc y
  obtain ⟨Y', hY', hY2⟩ := loc (y + z)
  set X := fun b : Drift => smearedDivergence η b ℓ y
  set Y := fun b : Drift => smearedDivergence η b ℓ (y + z)
  have hXm : Measurable X' := hX'.mono (Drift.sigma_le isOpen_ball.measurableSet) le_rfl
  have hYm : Measurable Y' := hY'.mono (Drift.sigma_le isOpen_ball.measurableSet) le_rfl
  set e := Real.exp (-(c * n))
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by rw [neg_nonpos]; positivity)
  have mXd : MemLp (X - X') 2 μ := hX2.trans_lt ENNReal.ofReal_lt_top
  have mYd : MemLp (Y - Y') 2 μ := hY2.trans_lt ENNReal.ofReal_lt_top
  have mX' : MemLp X' 2 μ := by
    have h := (hL y).sub mXd
    rwa [show (fun b : Drift => smearedDivergence η b ℓ y) - (X - X') = X' from
      sub_sub_cancel X X'] at h
  have mY' : MemLp Y' 2 μ := by
    have h := (hL (y + z)).sub mYd
    rwa [show (fun b : Drift => smearedDivergence η b ℓ (y + z)) - (Y - Y') = Y' from
      sub_sub_cancel Y Y'] at h
  have nX' : eLpNorm X' 2 μ ≤ ENNReal.ofReal ((N + E) / ℓ ^ 2) := by
    have e1 : X' = X - (X - X') := by simp
    rw [e1, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (eLpNorm_sub_le (by norm_num)).trans (add_le_add (hn1 y) (hX2.trans ?_))
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) he1)
  have hind : cov[X', Y'; μ] = 0 := by
    refine IndepFun.covariance_eq_zero ?_ mX' mY'
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (hμ.independent
      (ball y (‖z‖ / 2 - 1 / 2)) (ball (y + z) (‖z‖ / 2 - 1 / 2)) isOpen_ball isOpen_ball
      fun u hu w hw => ?_) hY'.comap_le) hX'.comap_le
    have h3 := dist_triangle4 y u w (y + z)
    rw [dist_self_add_right] at h3
    rw [mem_ball] at hu hw
    rw [dist_comm] at hu
    linarith
  have split : cov[X, Y; μ] = cov[X - X', Y; μ] + cov[X', Y - Y'; μ] := by
    rw [covariance_sub_left (hL y) mX' (hL (y + z)), covariance_sub_right mX' (hL (y + z)) mY',
      hind]
    ring
  rw [split]
  have c1 := abs_cov_le_mul mXd (hL (y + z)) (by positivity) (by positivity) hX2 (hn1 (y + z))
  have c2 := abs_cov_le_mul mX' mYd (by positivity) (by positivity) nX' hY2
  have e3 : c / 16 * (‖z‖ / ℓ) = c * n := by rw [hnn]; field_simp
  rw [e3]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add c1 c2
    _ = E * (2 * N + E) / ℓ ^ 4 * e := by field_simp; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

/-! ### Moments of `|γ|` -/

/-- The moments of a function with the two bounds of `exists_decay`, §9.1. -/
lemma exists_moment_bound {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (k : ℕ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (γ : Plane → ℝ) (Cst g ℓ : ℝ), Measurable γ → 1 ≤ Cst → 0 < g → 0 < ℓ →
      1 ≤ Real.log g⁻¹ → 8 * c ≤ Real.log g⁻¹ → (∀ z, |γ z| ≤ C * Cst * g / ℓ ^ 4) →
      (∀ z, 16 * ℓ ≤ ‖z‖ → |γ z| ≤ C / ℓ ^ 4 * Real.exp (-(c * (‖z‖ / ℓ)))) →
      Integrable (fun z => ‖z‖ ^ k * |γ z|) ∧ ℓ ^ 2 * ∫ z, ‖z‖ ^ k * |γ z| ≤
        D * Cst * g * Real.log g⁻¹ ^ (k + 2) * ℓ ^ k := by
  obtain ⟨K, hK, h⟩ := exists_exp_moment k (κ := c / 2) (by positivity)
  have hp := Real.pi_pos
  refine ⟨C * Real.pi * (2 / c) ^ (k + 2) + C * K, by positivity, ?_⟩
  intro γ Cst g ℓ hγ hCst hg hℓ hL1 hL2 h1 h2
  obtain ⟨m1, m2⟩ := h ℓ hℓ
  set L := Real.log g⁻¹ with hL
  set T := 2 / c * L with hT
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by positivity
  have hT16 : 16 ≤ T := by
    rw [hT, div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  have hTe : Real.exp (-(c / 2 * T)) = g := by
    have : c / 2 * T = L := by rw [hT]; field_simp
    rw [this, hL, Real.log_inv, neg_neg, Real.exp_log hg]
  set B := closedBall (0 : Plane) (T * ℓ)
  have hi : Integrable (B.indicator fun _ => (T * ℓ) ^ k * (C * Cst * g / ℓ ^ 4)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have key (z : Plane) : ‖z‖ ^ k * |γ z| ≤ B.indicator (fun _ => (T * ℓ) ^ k *
      (C * Cst * g / ℓ ^ 4)) z +
        C / ℓ ^ 4 * g * (‖z‖ ^ k * Real.exp (-(c / 2 * (‖z‖ / ℓ)))) := by
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      have h3 : ‖z‖ ≤ T * ℓ := by simpa [B] using hz
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      gcongr
      exact h1 z
    · rw [indicator_of_notMem hz, zero_add]
      have h3 : T * ℓ < ‖z‖ := by simpa [B] using hz
      have h4 : T ≤ ‖z‖ / ℓ := by rw [le_div_iff₀ hℓ]; exact h3.le
      have h5 := h2 z (by nlinarith)
      have h6 : Real.exp (-(c * (‖z‖ / ℓ))) ≤ g * Real.exp (-(c / 2 * (‖z‖ / ℓ))) := by
        rw [← hTe, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith
      calc _ ≤ ‖z‖ ^ k * (C / ℓ ^ 4 * (g * Real.exp (-(c / 2 * (‖z‖ / ℓ))))) := by
            gcongr
            exact h5.trans (by gcongr)
        _ = _ := by ring
  have hi2 := hi.add (m1.const_mul (C / ℓ ^ 4 * g))
  have hI : Integrable fun z => ‖z‖ ^ k * |γ z| := by
    refine hi2.mono' ((by fun_prop : Continuous fun z : Plane => ‖z‖ ^ k).measurable.mul
      (continuous_abs.measurable.comp hγ)).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact key z
  refine ⟨hI, ?_⟩
  have h3 := integral_mono hI hi2 key
  simp only [Pi.add_apply] at h3
  rw [integral_add hi (m1.const_mul _), integral_indicator_const _ measurableSet_closedBall,
    volume_real_closedBall _ (by positivity), integral_const_mul, smul_eq_mul] at h3
  have hL2' : 1 ≤ L ^ (k + 2) := one_le_pow₀ hL1
  calc _ ≤ ℓ ^ 2 * (Real.pi * (T * ℓ) ^ 2 * ((T * ℓ) ^ k * (C * Cst * g / ℓ ^ 4)) +
        C / ℓ ^ 4 * g * (K * ℓ ^ (k + 2))) := by
        gcongr
        exact h3.trans (by gcongr)
    _ = C * Real.pi * (2 / c) ^ (k + 2) * Cst * g * L ^ (k + 2) * ℓ ^ k +
        C * K * (1 * 1) * g * ℓ ^ k := by
        rw [hT, mul_pow (2 / c * L) ℓ k, mul_pow (2 / c) L k]
        generalize 2 / c = q
        field_simp
        ring
    _ ≤ C * Real.pi * (2 / c) ^ (k + 2) * Cst * g * L ^ (k + 2) * ℓ ^ k +
        C * K * (Cst * L ^ (k + 2)) * g * ℓ ^ k := by gcongr
    _ = _ := by ring

end PlanarDrift.DensOctave
