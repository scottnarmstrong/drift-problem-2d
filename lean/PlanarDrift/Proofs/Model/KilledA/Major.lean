module

public import PlanarDrift.Proofs.Model.KilledA.Barrier
public import PlanarDrift.Proofs.Model.SetupResolvent

/-! The bound of the observed resolvents of a set in a disk of radius `D`, for `θ ≥ 0`, by the
kernel `C (1 + log⁺ (D/|x-y|))`, uniformly in the drift: two steps
of the resolvent equation with the mass
`D⁻²`, and the explicit supersolution (§5.1, §7.1). With it, and with the bound for `θ > 0`,
the double limit gives solutions for `𝓛` and for `𝓛*`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

variable {η θ : ℝ} {b : Plane → Plane} {U : Set Plane}

/-- The bound `C (1 + log⁺ (D/|w|))`. -/
@[expose] noncomputable def logKer (C D : ℝ) (w : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (C * (1 + Real.posLog (D / ‖w‖)))

theorem measurable_logKer (C D : ℝ) : Measurable (logKer C D) := by
  have h : Measurable fun w : Plane => Real.posLog (D / ‖w‖) :=
    Real.continuous_posLog.measurable.comp (measurable_const.div measurable_norm)
  exact ((measurable_const.add h).const_mul C).ennreal_ofReal

theorem logKer_sub_comm (C D : ℝ) (x y : Plane) : logKer C D (x - y) = logKer C D (y - x) := by
  rw [logKer, logKer, norm_sub_rev]

private theorem prof_inv {c D : ℝ} (hD : 0 < D) (w : Plane) : prof c (D⁻¹ • w) =
    ENNReal.ofReal ((1 + Real.posLog (D / ‖w‖)) * Real.exp (-(c * (D⁻¹ * ‖w‖)))) := by
  rw [prof, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hD.le), mul_inv, inv_inv, div_eq_mul_inv]

theorem prof_inv_le {c C D : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hD : 0 < D) (w : Plane) :
    ENNReal.ofReal C * prof c (D⁻¹ • w) ≤ logKer C D w := by
  have h : 0 ≤ Real.posLog (D / ‖w‖) := Real.posLog_nonneg
  rw [prof_inv hD, ← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.2 ?_)) hC)
  have : 0 ≤ c * (D⁻¹ * ‖w‖) := by positivity
  linarith

theorem logKer_le_prof {C D R : ℝ} (hC : 0 ≤ C) (hD : 0 < D) {w : Plane} (hw : ‖w‖ ≤ R * D) :
    logKer C D w ≤ ENNReal.ofReal (C * Real.exp R) * prof 1 (D⁻¹ • w) := by
  have h : 0 ≤ Real.posLog (D / ‖w‖) := Real.posLog_nonneg
  rw [prof_inv hD, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 ≤ Real.exp R * Real.exp (-(1 * (D⁻¹ * ‖w‖))) := by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have : D⁻¹ * ‖w‖ ≤ R := by rw [inv_mul_le_iff₀ hD]; linarith
    linarith
  calc C * (1 + Real.posLog (D / ‖w‖)) ≤ C * (1 + Real.posLog (D / ‖w‖)) *
        (Real.exp R * Real.exp (-(1 * (D⁻¹ * ‖w‖)))) := le_mul_of_one_le_right (by positivity) h1
    _ = _ := by ring

theorem lintegral_logKer_sq_le (R : ℝ) : ∃ J : ℝ, 0 ≤ J ∧ ∀ C D : ℝ, 0 ≤ C → 0 < D →
    ∫⁻ w in Metric.ball 0 (R * D), logKer C D w ^ 2 ≤ ENNReal.ofReal ((J * C * D) ^ 2) := by
  set I := ∫⁻ w, prof 1 w ^ 2 with hI
  have hIt : I ≠ ∞ := (lintegral_prof_sq_lt_top one_pos).ne
  refine ⟨Real.exp R * √I.toReal, by positivity, fun C D hC hD => ?_⟩
  have hm : Measurable fun w : Plane => prof 1 (D⁻¹ • w) :=
    (measurable_prof 1).comp (by fun_prop)
  calc ∫⁻ w in Metric.ball 0 (R * D), logKer C D w ^ 2
      ≤ ∫⁻ w in Metric.ball 0 (R * D),
          (ENNReal.ofReal (C * Real.exp R) * prof 1 (D⁻¹ • w)) ^ 2 := by
        refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
        gcongr
        exact logKer_le_prof hC hD (mem_ball_zero_iff.1 hw).le
    _ ≤ ∫⁻ w, (ENNReal.ofReal (C * Real.exp R) * prof 1 (D⁻¹ • w)) ^ 2 :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (C * Real.exp R) ^ 2 * (ENNReal.ofReal (D⁻¹ ^ 2)⁻¹ * I) := by
        simp only [mul_pow]
        rw [lintegral_const_mul _ (hm.pow_const 2),
          lintegral_smul_eq (inv_pos.2 hD) ((measurable_prof 1).pow_const 2)]
    _ = _ := by
        obtain ⟨i, hi⟩ : ∃ i, i = I.toReal := ⟨_, rfl⟩
        have hi0 : 0 ≤ i := hi ▸ ENNReal.toReal_nonneg
        rw [← hi, ← ENNReal.ofReal_toReal hIt, ← hi, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hi0, inv_pow, inv_inv]
        ring

/-- The bound of the kernels and of their mass. -/
theorem exists_logKer (hK : Resolvent.Kernel.Stmt)
    (hD : Bg.DriftHolder.Stmt) {A : ℝ} (hA : 0 ≤ A) : ∃ C N : ℝ, 0 ≤ C ∧ 0 ≤ N ∧
    ∀ (η θ D : ℝ) (b : Plane → Plane) (z : Plane) (U : Set Plane), IsBorn η b → 0 ≤ θ → 0 < D →
      η * D ≤ A → U ⊆ Metric.ball z D → ∀ᶠ j in atTop, 0 < θ + rate η j ∧ ∀ n,
        (∀ x, tot (bornDensity η b (θ + rate η j)) (ENNReal.ofReal (rate η j)) (innerSet U n) 1 x ≤
          ENNReal.ofReal (N * D ^ 2)) ∧
        ∀ x, ∀ᵐ y, kerSum (bornDensity η b (θ + rate η j)) (ENNReal.ofReal (rate η j))
          (innerSet U n) x y ≤ logKer C D (x - y) := by
  obtain ⟨N, hN, hbar⟩ := exists_barrier hA
  obtain ⟨C, c, hprof⟩ := exists_hasProf hK A
  set I := ∫⁻ w, prof c w ^ 2 with hI
  set σ : ℝ := C ^ 2 * I.toReal with hσ
  have hσ0 : 0 ≤ σ := by positivity
  refine ⟨|C| + σ * (1 + N), N, by positivity, hN,
    fun η θ D b z U hB hθ hD0 hηD hUb => ?_⟩
  have hη := hB.eta_nonneg
  have hP := (hprof η b hη hB.drift_meas hB.drift_le hB.meas).1
  have hC : 0 ≤ C := hP.nonneg
  rw [abs_of_nonneg hC]
  have hIt : I ≠ ∞ := (lintegral_prof_sq_lt_top hP.c_pos).ne
  have hF := hB.isFam hD
  filter_upwards [hbar η θ D b z hB hθ hD0 hηD, eventually_ge_atTop 1] with j hj' hj1
  set m := rate η j with hm
  have hj2 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hm0 : 0 < m := by rw [hm, rate]; positivity
  have hmH : 16 * η ^ 2 ≤ m := by rw [hm, rate]; linarith only [hj2]
  have hΛ : 0 < θ + m := by linarith only [hθ, hm0]
  refine ⟨hΛ, fun n => ?_⟩
  have hKm : MeasurableSet (innerSet U n) := (isClosed_innerSet U n).measurableSet
  have hj := hj' _ hKm ((innerSet_subset U n).trans hUb)
  set K := innerSet U n
  refine ⟨hj, fun x => ?_⟩
  have hd : 0 < (D ^ 2)⁻¹ := by positivity
  set t := θ + (D ^ 2)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have hst : D⁻¹ ≤ √t := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [inv_pow, ht]
    exact le_add_of_nonneg_left hθ
  have hAt : η ≤ A * √t := by
    have h1 : η ≤ A * D⁻¹ := by rwa [← div_eq_mul_inv, le_div_iff₀ hD0]
    exact h1.trans (by gcongr)
  have hk := hB.meas (θ + m) hΛ (by linarith only [hθ, hmH])
  have hk' := hB.meas (t + m) (by linarith only [ht0, hm0]) (by linarith only [ht0, hmH])
  set G := tot (bornDensity η b (θ + m)) (ENNReal.ofReal m) K with hG
  set a : Plane → ℝ≥0∞ := fun w => ENNReal.ofReal C * prof c (D⁻¹ • w) with ha
  have ham : Measurable a := ((measurable_prof c).comp (by fun_prop)).const_mul _
  have ha2 : ∫⁻ w, a w ^ 2 = ENNReal.ofReal (σ * D ^ 2) := by
    have h1 : Measurable fun w : Plane => prof c (D⁻¹ • w) := (measurable_prof c).comp (by fun_prop)
    simp only [ha, mul_pow]
    rw [lintegral_const_mul _ (h1.pow_const 2),
      lintegral_smul_eq (inv_pos.2 hD0) ((measurable_prof c).pow_const 2), ← hI,
      ← ENNReal.ofReal_toReal hIt, ← ENNReal.ofReal_pow hC,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hσ,
      inv_pow, inv_inv]
    congr 1
    ring
  -- one step
  have step : ∀ g, Measurable g → ∀ x,
      G g x ≤ conv a g x + ENNReal.ofReal (D ^ 2)⁻¹ * G (conv a g) x := by
    intro g hg x
    have hQ : ∀ x, tot (bornDensity η b (t + m)) (ENNReal.ofReal m) K g x ≤ conv a g x :=
      fun x => (hP.tot_innerSet_le hF ht0 hAt g hg j x).trans <| lintegral_mono fun y => by
        have := prof_smul_le hP.c_pos.le (inv_pos.2 hD0) hst (x - y)
        exact mul_le_mul_left (mul_le_mul_right this _) _
    refine (tot_le_comm hk hk' hKm hg (d := ENNReal.ofReal (D ^ 2)⁻¹) (fun g hg x => ?_) x).trans
      (add_le_add (hQ x) (mul_le_mul_right (tot_mono hQ x) _))
    have h1 := (hF.resolvent (Λ' := t + m) hΛ (by linarith) (by linarith) hg x).2
    rwa [show t + m - (θ + m) = (D ^ 2)⁻¹ by rw [ht]; ring] at h1
  have hG1 : ∀ s, Measurable s → ∀ (e : ℝ≥0∞), (∀ x, s x ≤ e) → ∀ x,
      G s x ≤ e * ENNReal.ofReal (N * D ^ 2) := by
    intro s hs e he x
    have h1 : G (fun y => e * (1 : Plane → ℝ≥0∞) y) x = e * G 1 x := by
      rw [hG, ← ap_kerSum hk hKm (measurable_one.const_mul e), ← ap_kerSum hk hKm measurable_one]
      exact ap_const_mul (measurable_kerSum hk) measurable_one e x
    calc G s x ≤ G (fun y => e * (1 : Plane → ℝ≥0∞) y) x :=
          tot_mono (fun y => by simpa using he y) x
      _ ≤ _ := by rw [h1]; gcongr; exact hj x
  -- two convolutions
  have hcc : ∀ g, Measurable g → ∀ x,
      conv a (conv a g) x ≤ ENNReal.ofReal (σ * D ^ 2) * ∫⁻ y, g y := by
    intro g hg x
    have e1 : conv a (conv a g) x = ∫⁻ w, ∫⁻ y, a (x - y) * a (y - w) * g w := by
      have h1 : ∀ y, a (x - y) * conv a g y = ∫⁻ w, a (x - y) * a (y - w) * g w := fun y => by
        have h2 : Measurable fun w => a (y - w) * g w := (ham.comp (by fun_prop)).mul hg
        rw [conv, ← lintegral_const_mul _ h2]
        simp only [mul_assoc]
      rw [conv]
      simp only [h1]
      refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      exact ((ham.comp (by fun_prop)).mul (ham.comp (by fun_prop))).mul (hg.comp measurable_snd)
    rw [e1, ← lintegral_const_mul _ hg]
    refine lintegral_mono fun w => ?_
    have h3 : Measurable fun y => a (x - y) := ham.comp (by fun_prop)
    have h4 : Measurable fun y => a (y - w) := ham.comp (by fun_prop)
    have h5 : Measurable fun y => a (x - y) * a (y - w) := h3.mul h4
    rw [lintegral_mul_const _ h5]
    refine mul_le_mul_left ?_ _
    refine le_of_sq_le_sq ((sq_lintegral_mul_le h3 h4).trans (le_of_eq ?_))
    rw [lintegral_sub_left_eq_self (fun w => a w ^ 2) x,
      lintegral_sub_right_eq_self (fun w => a w ^ 2) w, ha2, ← sq]
  have hle : ∀ g, Measurable g → ap (kerSum (bornDensity η b (θ + m)) (ENNReal.ofReal m) K) g x ≤
      ap (fun x y => a (x - y) + ENNReal.ofReal (σ * (1 + N))) g x := by
    intro g hg
    have hcm := measurable_conv ham hg
    rw [ap_kerSum hk hKm hg]
    have h1 : ap (fun x y => a (x - y) + ENNReal.ofReal (σ * (1 + N))) g x =
        conv a g x + ENNReal.ofReal (σ * (1 + N)) * ∫⁻ y, g y := by
      have h2 : Measurable fun y => a (x - y) * g y := (ham.comp (by fun_prop)).mul hg
      rw [ap]
      simp only [add_mul]
      rw [lintegral_add_left h2, lintegral_const_mul _ hg]
      rfl
    rw [h1]
    have h3 := hG1 _ (measurable_conv ham hcm) _ (hcc g hg) x
    calc G g x ≤ conv a g x + ENNReal.ofReal (D ^ 2)⁻¹ * (conv a (conv a g) x +
          ENNReal.ofReal (D ^ 2)⁻¹ * G (conv a (conv a g)) x) :=
          (step g hg x).trans (add_le_add le_rfl (mul_le_mul_right (step _ hcm x) _))
      _ ≤ conv a g x + ENNReal.ofReal (D ^ 2)⁻¹ * (ENNReal.ofReal (σ * D ^ 2) * (∫⁻ y, g y) +
          ENNReal.ofReal (D ^ 2)⁻¹ * (ENNReal.ofReal (σ * D ^ 2) * (∫⁻ y, g y) *
            ENNReal.ofReal (N * D ^ 2))) :=
          add_le_add le_rfl (mul_le_mul_right
            (add_le_add (hcc g hg x) (mul_le_mul_right h3 _)) _)
      _ = conv a g x + ENNReal.ofReal (D ^ 2)⁻¹ * (ENNReal.ofReal (σ * D ^ 2) +
          ENNReal.ofReal (D ^ 2)⁻¹ * (ENNReal.ofReal (σ * D ^ 2) *
            ENNReal.ofReal (N * D ^ 2))) * ∫⁻ y, g y := by ring
      _ = _ := by
          have h4 : 0 ≤ σ * D ^ 2 := mul_nonneg hσ0 (sq_nonneg D)
          have h5 : 0 ≤ (D ^ 2)⁻¹ * (σ * D ^ 2 * (N * D ^ 2)) :=
            mul_nonneg hd.le (mul_nonneg h4 (mul_nonneg hN (sq_nonneg D)))
          rw [← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_add h4 h5,
            ← ENNReal.ofReal_mul hd.le]
          congr 3
          field_simp
  have hk2 : Measurable (Function.uncurry fun x y => a (x - y) + ENNReal.ofReal (σ * (1 + N))) :=
    (ham.comp (by fun_prop)).add_const _
  filter_upwards [ae_le_of_ap_le (measurable_kerSum hk) hle] with y hy
  refine hy.trans ((add_le_add (prof_inv_le hP.c_pos.le hC hD0 (x - y)) le_rfl).trans ?_)
  have h0 : 0 ≤ Real.posLog (D / ‖x - y‖) := Real.posLog_nonneg
  have h1 : 0 ≤ σ * (1 + N) := mul_nonneg hσ0 (add_nonneg zero_le_one hN)
  rw [logKer, ← ENNReal.ofReal_add (mul_nonneg hC (add_nonneg zero_le_one h0)) h1]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ σ * (1 + N) * Real.posLog (D / ‖x - y‖) := mul_nonneg h1 h0
  linarith only [this]

/-- The bound for a set in a disk, for `𝓛`. -/
theorem isMajor_ball (hK : Resolvent.Kernel.Stmt)
    (hD : Bg.DriftHolder.Stmt) (hB : IsBorn η b) (hθ : 0 ≤ θ) (hUb : Bornology.IsBounded U)
    (R : ℝ) :
    (∃ h C₁ C₂ j₁, IsMajor η θ U (Metric.ball 0 R) (bornDensity η b) h C₁ C₂ j₁) ∧
    ∃ h C₁ C₂ j₁, IsMajor η θ U (Metric.ball 0 R) (fun Λ y x => bornDensity η b Λ x y)
      h C₁ C₂ j₁ := by
  obtain ⟨D₁, hD₁⟩ := hUb.subset_ball (0 : Plane)
  set D := |D₁| + 1 with hDd
  have hD0 : 0 < D := by positivity
  have hUD : U ⊆ Metric.ball 0 D := hD₁.trans (Metric.ball_subset_ball (by
    linarith [le_abs_self D₁]))
  have hη := hB.eta_nonneg
  obtain ⟨C, N, hC, hN, key⟩ := exists_logKer hK hD (A := η * D) (by positivity)
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (key η θ D b 0 U hB hθ hD0 le_rfl hUD)
  set r := (D + |R|) / D with hr
  have hrD : r * D = D + |R| := div_mul_cancel₀ _ hD0.ne'
  obtain ⟨J, hJ, hJb⟩ := lintegral_logKer_sq_le r
  set B := Metric.ball (0 : Plane) (r * D) with hBd
  have hBm : MeasurableSet B := measurableSet_ball
  set h : Plane → ℝ≥0∞ := B.indicator (logKer C D) with hh
  have hhm : Measurable h := (measurable_logKer C D).indicator hBm
  have hsq : ∫⁻ w, h w ^ 2 ≤ ENNReal.ofReal ((J * C * D) ^ 2) := by
    refine le_trans (le_of_eq ?_) (hJb C D hC hD0)
    rw [← lintegral_indicator hBm]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ B <;> simp [hh, hw]
  have hint : ∫⁻ w, h w ≠ ∞ := by
    have h1 : ∫⁻ w, h w = ∫⁻ w, h w * B.indicator 1 w := lintegral_congr fun w => by
      by_cases hw : w ∈ B <;> simp [hh, hw]
    have h2 := sq_lintegral_mul_le (κ := volume) hhm (measurable_one.indicator hBm)
    rw [← h1] at h2
    have h3 : ∫⁻ w : Plane, B.indicator (1 : Plane → ℝ≥0∞) w ^ 2 = volume B := by
      rw [← lintegral_indicator_one hBm]
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ B <;> simp [hw]
    rw [h3] at h2
    intro h4
    rw [h4, ENNReal.top_pow two_ne_zero, top_le_iff] at h2
    exact ENNReal.mul_ne_top (hsq.trans_lt ENNReal.ofReal_lt_top).ne measure_ball_lt_top.ne h2
  have hle : ∀ x ∈ U, ∀ y ∈ Metric.ball (0 : Plane) R, logKer C D (x - y) = h (x - y) := by
    intro x hx y hy
    refine (indicator_of_mem ?_ _).symm
    rw [hBd, mem_ball_zero_iff, hrD]
    have h1 := mem_ball_zero_iff.1 (hUD hx)
    have h2 := mem_ball_zero_iff.1 hy
    exact (norm_sub_le x y).trans_lt (by linarith [le_abs_self R])
  have hmk : ∀ j, j₁ ≤ j → Measurable (Function.uncurry (bornDensity η b (θ + rate η j))) :=
    fun j hj => hB.meas _ (hj₁ j hj).1
      (by unfold rate; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  refine ⟨⟨h, _, J * C * D, j₁, hhm, ENNReal.toReal_nonneg, by positivity,
    (ENNReal.ofReal_toReal hint).ge, hsq, fun j hj n g hg hgW => .of_forall fun x hx => ?_⟩,
    ⟨h, _, J * C * D, j₁, hhm, ENNReal.toReal_nonneg, by positivity,
    (ENNReal.ofReal_toReal hint).ge, hsq, fun j hj n g hg hgW => ?_⟩⟩
  · rw [← ap_kerSum (hmk j hj) (isClosed_innerSet U n).measurableSet hg]
    refine lintegral_mono_ae ?_
    filter_upwards [((hj₁ j hj).2 n).2 x] with y hy
    by_cases hyW : y ∈ Metric.ball (0 : Plane) R
    · rw [← hle x (innerSet_subset U n hx) y hyW]
      gcongr
    · simp [hgW y hyW]
  · rw [← ap_kerSum_flip (hmk j hj) (isClosed_innerSet U n).measurableSet hg]
    have h1 := (Measure.ae_ae_comm (μ := (volume : Measure Plane))
      (ν := (volume : Measure Plane)) (p := fun x y => kerSum (bornDensity η b (θ + rate η j))
      (ENNReal.ofReal (rate η j)) (innerSet U n) x y ≤ logKer C D (x - y))
      (measurableSet_le (measurable_kerSum (hmk j hj))
      ((measurable_logKer C D).comp (measurable_fst.sub measurable_snd)))).1
      (.of_forall ((hj₁ j hj).2 n).2)
    filter_upwards [h1] with x hx hxK
    refine lintegral_mono_ae ?_
    filter_upwards [hx] with y hy
    by_cases hyW : y ∈ Metric.ball (0 : Plane) R
    · rw [← hle x (innerSet_subset U n hxK) y hyW, logKer_sub_comm]
      gcongr
    · simp [hgW y hyW]

theorem IsMajor.mono {H : ℝ} {W W' : Set Plane} {k : ℝ → Plane → Plane → ℝ≥0∞}
    {h : Plane → ℝ≥0∞} {C₁ C₂ : ℝ} {j₁ : ℕ} (hM : IsMajor H θ U W' k h C₁ C₂ j₁) (hW : W ⊆ W') :
    IsMajor H θ U W k h C₁ C₂ j₁ :=
  ⟨hM.meas, hM.nonneg₁, hM.nonneg₂, hM.int, hM.sq, fun j hj n g hg h0 =>
    hM.le j hj n g hg fun x hx => h0 x fun h => hx (hW h)⟩

/-- `killedDensity` is the double limit. -/
theorem isDouble (hB : IsBorn η b) (hθ : 0 ≤ θ) (U : Set Plane) :
    IsDouble η θ U (bornDensity η b)
      (fun n j => kerSum (bornDensity η b (θ + rate η j)) (ENNReal.ofReal (rate η j))
        (innerSet U n))
      (killedDensity U η b θ) := by
  have hm : ∀ j, 0 < θ + rate η j →
      Measurable (Function.uncurry (bornDensity η b (θ + rate η j))) := fun j hj =>
    hB.meas _ hj (by unfold rate; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  refine ⟨fun n j hj => measurable_kerSum (hm j hj), fun n j hj g hg =>
    ap_kerSum (hm j hj) (isClosed_innerSet U n).measurableSet hg, fun j x y n n' h => ?_,
    fun x y => ?_⟩
  · simp only [← observedDensity_eq]
    exact observedDensity_mono (innerSet_monotone U h) x y
  · simp only [← observedDensity_eq]
    rfl

theorem IsDouble.flip {H : ℝ} {k : ℝ → Plane → Plane → ℝ≥0∞} {kk : Plane → Plane → ℝ≥0∞}
    (hm : ∀ j, 0 < θ + rate H j → Measurable (Function.uncurry (k (θ + rate H j))))
    (h : IsDouble H θ U k (fun n j => kerSum (k (θ + rate H j)) (ENNReal.ofReal (rate H j))
      (innerSet U n)) kk) :
    IsDouble H θ U (fun Λ y x => k Λ x y) (fun n j y x => kerSum (k (θ + rate H j))
      (ENNReal.ofReal (rate H j)) (innerSet U n) x y) (fun y x => kk x y) :=
  ⟨fun n j hj => (h.meas n j hj).comp measurable_swap, fun n j hj _ hg =>
    ap_kerSum_flip (hm j hj) (isClosed_innerSet U n).measurableSet hg, fun j x y => h.mono j y x,
    fun x y => h.eq y x⟩

end PlanarDrift.KilledAux
