module

public import PlanarDrift.Proofs.Model.KilledA.Assemble
import PlanarDrift.Proofs.Bg.Basic.L2

/-! Target `Killed.Kernel`: the bounds of the kernel and of the solutions in a set in a disk of
radius `D`, uniformly in the drift (§5.1, §7.1). At every pair of points the bound of the
kernel follows from the bound almost everywhere, since `G = B + m G 1_K B` and `m B` concentrates on
the diagonal as `m → ∞`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift

namespace KilledAux

variable {α β η θ H : ℝ} {b : Plane → Plane} {U : Set Plane}

private theorem posLog_two_mul (t : ℝ) : Real.posLog (2 * t) ≤ 1 + Real.posLog t := by
  have h1 := Real.posLog_mul (x := 2) (y := t)
  have h2 : Real.posLog 2 ≤ 1 := by
    rw [Real.posLog_eq_log (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  linarith

private theorem tendsto_error {c δ a : ℝ} (hc : 0 < c) (hδ : 0 < δ) (e : ℝ) :
    Tendsto (fun s : ℝ => (2 * s ^ 2 * a + 1) * (e * Real.exp (-(c * (s * δ))))) atTop (𝓝 0) := by
  have hcδ : 0 < c * δ := by positivity
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hs : Tendsto (fun s : ℝ => c * δ * s) atTop atTop := tendsto_id.const_mul_atTop hcδ
  have h2 := ((h1.comp hs).const_mul (2 * a * e / (c * δ) ^ 2)).add ((h0.comp hs).const_mul e)
  rw [mul_zero, mul_zero, add_zero] at h2
  refine h2.congr fun s => ?_
  simp only [Function.comp_apply, pow_zero, one_mul]
  rw [show -(c * δ * s) = -(c * (s * δ)) by ring]
  field_simp

/-- The bound of the kernel at every pair of points. -/
theorem exists_killedDensity_le {A : ℝ} (hA : 0 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (η θ D : ℝ) (b : Plane → Plane) (z : Plane) (U : Set Plane), IsBorn η b → 0 ≤ θ → 0 < D →
      η * D ≤ A → U ⊆ Metric.ball z D → ∀ x y, x ≠ y →
        killedDensity U η b θ x y ≤ logKer C D (x - y) := by
  obtain ⟨C, N, hC, hN, key⟩ := exists_logKer Resolvent.Kernel.proof Bg.DriftHolder.proof hA
  obtain ⟨C', c, hprof⟩ := exists_hasProf Resolvent.Kernel.proof 1
  set I := ∫⁻ w, prof c w with hI
  refine ⟨2 * |C'| * I.toReal * (C * 2), by positivity,
    fun η θ D b z U hB hθ hD hηD hU x y hxy => ?_⟩
  have hη := hB.eta_nonneg
  obtain ⟨hP, hP'⟩ := hprof η b hη hB.drift_meas hB.drift_le hB.meas
  have hc := hP.c_pos
  have hC' : 0 ≤ C' := hP.nonneg
  have hIt : I ≠ ∞ := (lintegral_prof_lt_top hc).ne
  rw [abs_of_nonneg hC']
  have hxy0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set δ := ‖x - y‖ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set M := ENNReal.ofReal (C * 2 * (1 + Real.posLog (D / ‖x - y‖))) with hM
  set ε : ℝ → ℝ := fun s => (2 * s ^ 2 * (N * D ^ 2) + 1) * (C' * Real.exp (-(c * (s * δ)))) with hε
  have hlog : ∀ w : Plane, δ ≤ ‖w‖ → logKer C D w ≤ M := fun w hw => by
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : D / ‖w‖ ≤ 2 * (D / ‖x - y‖) := by
      calc D / ‖w‖ ≤ D / δ := div_le_div_of_nonneg_left hD.le hδ0 hw
        _ = _ := by rw [hδ]; ring
    have h2 : Real.posLog (D / ‖w‖) ≤ 1 + Real.posLog (D / ‖x - y‖) :=
      (Real.posLog_le_posLog (by have : 0 ≤ D / ‖w‖ := by positivity
                                 linarith) h1).trans (posLog_two_mul _)
    have h3 : 0 ≤ Real.posLog (D / ‖x - y‖) := Real.posLog_nonneg
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [h2, h3]) hC
  have hgoal : logKer (2 * C' * I.toReal * (C * 2)) D (x - y) = 2 * ENNReal.ofReal C' * I * M := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    have hI2 : I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hIt).symm
    have h3 : 0 ≤ Real.posLog (D / ‖x - y‖) := Real.posLog_nonneg
    set q := Real.posLog (D / ‖x - y‖) with hq
    rw [logKer, ← hq, h2, hM]
    conv_rhs => rw [hI2]
    rw [← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hgoal]
  refine iSup_le fun n => ?_
  have hlim : Tendsto (fun j : ℕ => 2 * ENNReal.ofReal C' * I * M + ENNReal.ofReal (ε √(θ + j)))
      atTop (𝓝 (2 * ENNReal.ofReal C' * I * M + ENNReal.ofReal 0)) :=
    tendsto_const_nhds.add (ENNReal.tendsto_ofReal
      ((tendsto_error hc hδ0 C').comp (HasProf.tendsto_sqrt θ)))
  rw [ENNReal.ofReal_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [key η θ D b z U hB hθ hD hηD hU, hP.eventually_le one_pos hθ,
    (HasProf.tendsto_sqrt θ).eventually_ge_atTop δ⁻¹] with j h1 h2 h3
  obtain ⟨hΛ, h1⟩ := h1
  obtain ⟨h1N, h1C⟩ := h1 n
  obtain ⟨hj, hrate, hBle⟩ := h2
  have hrate0 := rate_nonneg η j
  have hk := hB.meas (θ + rate η j) hΛ
    (by unfold rate; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  set s := √(θ + j) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hj
  have hs2 : s ^ 2 = θ + j := Real.sq_sqrt hj.le
  have hsδ : 1 ≤ s * δ := by
    have := mul_le_mul_of_nonneg_right h3 hδ0.le
    rwa [inv_mul_cancel₀ hδ0.ne'] at this
  set m := rate η j with hm
  set K := innerSet U n with hK
  have hKm : MeasurableSet K := (isClosed_innerSet U n).measurableSet
  set B := bornDensity η b (θ + m) with hBdef
  set G := kerSum B (ENNReal.ofReal m) K with hG
  set E := ENNReal.ofReal (C' * Real.exp (-(c * (s * δ)))) with hE
  have hfar : ∀ z y, z ≠ y → δ ≤ ‖z - y‖ → B z y ≤ E := fun z y hzy hz => by
    rw [hE, ENNReal.ofReal_mul hC']
    exact (hBle z y hzy).trans (mul_le_mul_right (prof_smul_le_exp hc.le hs0 hsδ hz) _)
  refine (iInf₂_le j hΛ).trans ?_
  change observedDensity η b θ m K x y ≤ _
  rw [observedDensity_eq]
  change G x y ≤ _
  -- the integral near `y`, and far from `y`
  have hGm : Measurable (G x) := (measurable_kerSum hk).of_uncurry_left
  have hBm : Measurable fun z => B z y := hk.of_uncurry_right
  have hpt : ∀ᵐ z, G x z * B z y ≤ M * (ENNReal.ofReal C' * prof c (s • (y - z))) + G x z * E := by
    filter_upwards [h1C x, Measure.ae_ne volume y] with z hz hzy
    rcases le_total δ ‖z - y‖ with h4 | h4
    · exact (mul_le_mul_right (hfar z y hzy h4) _).trans le_add_self
    · refine (mul_le_mul' (hz.trans (hlog _ ?_)) ?_).trans le_self_add
      · have h5 : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := norm_sub_le_norm_sub_add_norm_sub x z y
        rw [hδ] at h4 ⊢
        linarith
      · rw [prof_sub_comm]
        exact hBle z y hzy
  have hGint : ∫⁻ z in K, G x z ≤ ENNReal.ofReal (N * D ^ 2) := by
    refine (setLIntegral_le_lintegral _ _).trans (le_trans (le_of_eq ?_) (h1N x))
    rw [← ap_kerSum hk hKm measurable_one]
    simp [ap, hG]
  have hprofm : Measurable fun z => ENNReal.ofReal C' * prof c (s • (y - z)) :=
    (HasProf.measurable_prof_smul s c y).const_mul _
  have hInt : ∫⁻ z in K, G x z * B z y ≤
      M * (ENNReal.ofReal C' * (ENNReal.ofReal (s ^ 2)⁻¹ * I)) +
        ENNReal.ofReal (N * D ^ 2) * E := by
    calc ∫⁻ z in K, G x z * B z y
        ≤ ∫⁻ z in K, (M * (ENNReal.ofReal C' * prof c (s • (y - z))) + G x z * E) :=
          lintegral_mono_ae (ae_restrict_of_ae hpt)
      _ = M * (∫⁻ z in K, ENNReal.ofReal C' * prof c (s • (y - z))) + (∫⁻ z in K, G x z) * E := by
          rw [lintegral_add_left (hprofm.const_mul M), lintegral_const_mul _ hprofm,
            lintegral_mul_const _ hGm]
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_right ?_ M) (mul_le_mul_left hGint E)
          refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
          rw [lintegral_const_mul _ (HasProf.measurable_prof_smul s c y),
            lintegral_smul_sub_eq hs0 (measurable_prof c)]
  have hm2 : ENNReal.ofReal m ≤ ENNReal.ofReal (2 * s ^ 2) :=
    ENNReal.ofReal_le_ofReal (by rw [hs2]; exact hrate)
  calc G x y = B x y + ENNReal.ofReal m * ∫⁻ z in K, G x z * B z y := kerSum_eq hk x y
    _ ≤ E + ENNReal.ofReal (2 * s ^ 2) * (M * (ENNReal.ofReal C' * (ENNReal.ofReal (s ^ 2)⁻¹ * I)) +
          ENNReal.ofReal (N * D ^ 2) * E) :=
        add_le_add (hfar x y hxy (half_le_self (norm_nonneg _))) (mul_le_mul' hm2 hInt)
    _ = (ENNReal.ofReal (2 * s ^ 2) * ENNReal.ofReal (s ^ 2)⁻¹) * ENNReal.ofReal C' * I * M +
          (ENNReal.ofReal (2 * s ^ 2) * ENNReal.ofReal (N * D ^ 2) * E + E) := by ring
    _ = _ := by
        have h0 : 0 ≤ 2 * s ^ 2 := mul_nonneg zero_le_two (sq_nonneg s)
        have e1 : ENNReal.ofReal (2 * s ^ 2) * ENNReal.ofReal (s ^ 2)⁻¹ = 2 := by
          rw [← ENNReal.ofReal_mul h0, mul_inv_cancel_right₀ (pow_pos hs0 2).ne',
            ENNReal.ofReal_ofNat]
        have e2 : ENNReal.ofReal (2 * s ^ 2) * ENNReal.ofReal (N * D ^ 2) * E + E =
            ENNReal.ofReal (ε s) := by
          have h1 : 0 ≤ C' * Real.exp (-(c * (s * δ))) := mul_nonneg hC' (Real.exp_pos _).le
          have h2 : 0 ≤ 2 * s ^ 2 * (N * D ^ 2) := mul_nonneg h0 (mul_nonneg hN (sq_nonneg D))
          rw [hE, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h2,
            ← ENNReal.ofReal_add (mul_nonneg h2 h1) h1, ← add_one_mul]
        rw [e1, e2]

/-! ### The bounds of the solutions -/

/-- The bound in `L^∞`, by the inequality of Cauchy and Schwarz. -/
theorem IsKilled.abs_le {kk kk' : Plane → Plane → ℝ≥0∞} (hk : IsKilled α β H θ b U kk)
    (hk' : IsKilled β α H θ b U kk') {C D J : ℝ} {z : Plane} (hC : 0 ≤ C) (hD : 0 < D)
    (hJ : ∫⁻ w in Metric.ball 0 (2 * D), logKer C D w ^ 2 ≤ ENNReal.ofReal ((J * C * D) ^ 2))
    (hJ0 : 0 ≤ J) (hU : U ⊆ Metric.ball z D)
    (hle : ∀ x y, x ≠ y → kk x y ≤ logKer C D (x - y)) {f : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) {u : Plane → ℝ}
    (hu : ∀ x, u x = ∫ y, (kk x y).toReal * f y) (x : Plane) :
    |u x| ≤ J * C * D * √(∫ y in U, f y ^ 2) := by
  have hUm := hk.isOpen.measurableSet
  by_cases hx : x ∈ U
  swap
  · rw [(hk.solve hk' hf hu).2.1 x hx, abs_zero]
    positivity
  set f₀ := hf.aestronglyMeasurable.mk f with hf₀
  have hfm : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfe : f =ᵐ[volume.restrict U] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf2 : ∫⁻ y in U, ENNReal.ofReal |f₀ y| ^ 2 = ENNReal.ofReal (√(∫ y in U, f y ^ 2) ^ 2) := by
    rw [Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun y => sq_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hfe] with y hy
    rw [← hy, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hlm : Measurable fun y => logKer C D (x - y) := (measurable_logKer C D).comp (by fun_prop)
  have h1 : ENNReal.ofReal |u x| ≤ ∫⁻ y in U, logKer C D (x - y) * ENNReal.ofReal |f₀ y| := by
    rw [hu x, ← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_indicator hUm]
    refine lintegral_mono_ae ?_
    filter_upwards [hk.ae_eq_zero_of_notMem hk' x, Measure.ae_ne volume x,
      (ae_restrict_iff' hUm).1 hfe] with y i1 i2 i3
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy, i3 hy, enorm_mul, Real.enorm_eq_ofReal_abs (f₀ y),
        Real.enorm_of_nonneg ENNReal.toReal_nonneg]
      gcongr
      exact ENNReal.ofReal_toReal_le.trans (hle x y i2.symm)
    · simp [i1 hy]
  have h2 : ∫⁻ y in U, logKer C D (x - y) ^ 2 ≤ ENNReal.ofReal ((J * C * D) ^ 2) := by
    refine le_trans ?_ hJ
    rw [← lintegral_indicator hUm, ← lintegral_indicator measurableSet_ball,
      ← lintegral_sub_left_eq_self ((Metric.ball (0 : Plane) (2 * D)).indicator _) x]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy, indicator_of_mem]
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      have := Metric.mem_ball.1 (hU hx)
      have := Metric.mem_ball'.1 (hU hy)
      linarith [dist_triangle x z y]
    · rw [indicator_of_notMem hy]
      exact zero_le
  have h3 := sq_lintegral_mul_le (κ := volume.restrict U) hlm
    (g := fun y => ENNReal.ofReal |f₀ y|) (measurable_norm.comp hfm).ennreal_ofReal
  rw [hf2] at h3
  have h4 : ENNReal.ofReal |u x| ≤ ENNReal.ofReal (J * C * D * √(∫ y in U, f y ^ 2)) := by
    refine h1.trans (le_of_sq_le_sq (h3.trans ?_))
    rw [ENNReal.ofReal_mul (by positivity), mul_pow, ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (p := J * C * D) (by positivity)]
    gcongr
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4

/-- The bound of the gradient, by the energy. -/
theorem Eqn.grad_le {A C D : ℝ} {z : Plane} (hD : 0 < D)
    (hU : U ⊆ Metric.ball z D) (hαβ : α = 0 ∨ β = 0) (hα : |α| ≤ H) (hβ : |β| ≤ H)
    (hHD : H * D ≤ A) (hθ : 0 ≤ θ) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {f u : Plane → ℝ}
    {p : Plane → Plane} (hf : MemLp f 2 (volume.restrict U)) (hu : IsH10 U u p)
    (h : Eqn U α β b (fun _ => θ) f 0 u p)
    (hC : ∀ x, |u x| ≤ C * D * √(∫ y in U, f y ^ 2)) :
    ∫ x in U, ‖p x‖ ^ 2 ≤ (1 + Real.pi * C ^ 2 * (1 + 2 * A ^ 2)) * D ^ 2 * ∫ y in U, f y ^ 2 := by
  set F := ∫ y in U, f y ^ 2 with hF
  have hF0 : 0 ≤ F := integral_nonneg fun y => sq_nonneg _
  have hH : 0 ≤ H := (abs_nonneg _).trans hα
  have e := h.energy hu hαβ hα hβ hb hb1 measurable_const (M := |θ|) (fun _ => le_rfl) hf
    MemLp.zero
  have hball : (volume : Measure Plane).real (Metric.ball z D) = Real.pi * D ^ 2 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hD.le]
    rw [mul_comm, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hvol : (volume : Measure Plane).real U ≤ Real.pi * D ^ 2 :=
    (measureReal_mono hU measure_ball_lt_top.ne).trans_eq hball
  have hfin : volume U < ∞ := (measure_mono hU).trans_lt measure_ball_lt_top
  have i1 : ∫ x in U, u x ^ 2 ≤ (C * D) ^ 2 * F * (Real.pi * D ^ 2) := by
    calc ∫ x in U, u x ^ 2 ≤ ∫ _ in U, (C * D) ^ 2 * F := by
          refine integral_mono hu.memLp.integrable_sq (integrableOn_const hfin.ne) fun x => ?_
          calc u x ^ 2 = |u x| ^ 2 := (sq_abs _).symm
            _ ≤ (C * D * √F) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
            _ = _ := by rw [mul_pow, Real.sq_sqrt hF0]
      _ = (C * D) ^ 2 * F * (volume : Measure Plane).real U := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hvol (mul_nonneg (sq_nonneg _) hF0)
  have i2 : ∫ x in U, f x * u x ≤ D ^ 2 / 2 * F + (∫ x in U, u x ^ 2) / (2 * D ^ 2) := by
    rw [hF, ← integral_const_mul, ← integral_div, ← integral_add (hf.integrable_sq.const_mul _)
      (hu.memLp.integrable_sq.div_const _)]
    refine integral_mono (hf.integrable_mul hu.memLp) ((hf.integrable_sq.const_mul _).add
      (hu.memLp.integrable_sq.div_const _)) fun x => ?_
    have h1 : D ^ 2 / 2 * f x ^ 2 + u x ^ 2 / (2 * D ^ 2) - f x * u x =
        (D * f x - u x / D) ^ 2 / 2 := by field_simp; ring
    have h2 : 0 ≤ (D * f x - u x / D) ^ 2 / 2 := by positivity
    change f x * u x ≤ _
    linarith only [h1, h2]
  have i3 : 0 ≤ ∫ x in U, θ * u x ^ 2 := integral_nonneg fun x => by positivity
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, add_zero] at e
  have i4 : (∫ x in U, u x ^ 2) / (2 * D ^ 2) ≤ C ^ 2 * D ^ 2 * F * Real.pi / 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := i1
      _ = _ := by ring
  have hHD0 : 0 ≤ H * D := by positivity
  have i5 : H ^ 2 * (∫ x in U, u x ^ 2) ≤ A ^ 2 * (C ^ 2 * D ^ 2 * F * Real.pi) := by
    calc H ^ 2 * (∫ x in U, u x ^ 2) ≤ H ^ 2 * ((C * D) ^ 2 * F * (Real.pi * D ^ 2)) :=
          mul_le_mul_of_nonneg_left i1 (sq_nonneg H)
      _ = (H * D) ^ 2 * (C ^ 2 * D ^ 2 * F * Real.pi) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hHD0 hHD 2)
          (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg C) (sq_nonneg D)) hF0) Real.pi_pos.le)
  linarith only [e, i2, i3, i4, i5]

/-- The bounds in the form of the statement. -/
private theorem IsKilled.bounds {kk kk' : Plane → Plane → ℝ≥0∞} (hk : IsKilled α β H θ b U kk)
    (hk' : IsKilled β α H θ b U kk') {A C D J C₀ : ℝ} {z : Plane} (hC : 0 ≤ C) (hD : 0 < D)
    (hJ : ∫⁻ w in Metric.ball 0 (2 * D), logKer C D w ^ 2 ≤ ENNReal.ofReal ((J * C * D) ^ 2))
    (hJ0 : 0 ≤ J) (hU : U ⊆ Metric.ball z D) (hαβ : α = 0 ∨ β = 0) (hα : |α| ≤ H) (hβ : |β| ≤ H)
    (hHD : H * D ≤ A) (hθ : 0 ≤ θ) (hle : ∀ x y, x ≠ y → kk x y ≤ logKer C D (x - y))
    (h₁ : J * C ≤ C₀) (h₂ : √(1 + Real.pi * (J * C) ^ 2 * (1 + 2 * A ^ 2)) ≤ C₀)
    {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict U)) {u : Plane → ℝ}
    (hu : ∀ x, u x = ∫ y, (kk x y).toReal * f y) :
    (∀ x, ENNReal.ofReal |u x| ≤ ENNReal.ofReal (C₀ * D) * eLpNorm f 2 (volume.restrict U)) ∧
      ∀ p, IsH10 U u p → eLpNorm p 2 (volume.restrict U) ≤
        ENNReal.ofReal (C₀ * D) * eLpNorm f 2 (volume.restrict U) := by
  have hb := hk.abs_le hk' hC hD hJ hJ0 hU hle hf hu
  have hC0 : 0 ≤ C₀ := (Real.sqrt_nonneg _).trans h₂
  have hn : eLpNorm f 2 (volume.restrict U) = ENNReal.ofReal √(∫ y in U, f y ^ 2) := by
    rw [eLpNorm_two_eq_ofReal_sqrt hf]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hn, ← ENNReal.ofReal_mul (by positivity)]
  refine ⟨fun x => ENNReal.ofReal_le_ofReal ((hb x).trans (by gcongr)), fun p hp => ?_⟩
  obtain ⟨-, -, -, q, hq, he⟩ := hk.solve hk' hf hu
  have hpq : p =ᵐ[volume.restrict U] q := hp.toIsH1.grad_unique hk.isOpen hq.toIsH1
  have h1 := he.grad_le hD hU hαβ hα hβ hHD hθ hk.drift_meas hk.drift_le hf hq hb
  rw [eLpNorm_congr_ae hpq, eLpNorm_two_eq_ofReal_sqrt hq.gradMemLp]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt h1).trans ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hD.le]
  gcongr

end KilledAux

open KilledAux

theorem Killed.Kernel.proof : Killed.Kernel.Stmt := by
  intro A
  obtain ⟨C, hC, hker⟩ := exists_killedDensity_le (abs_nonneg A)
  obtain ⟨J, hJ, hJb⟩ := lintegral_logKer_sq_le 2
  set C₀ := C + J * C + √(1 + Real.pi * (J * C) ^ 2 * (1 + 2 * A ^ 2)) with hC₀
  have hs := Real.sqrt_nonneg (1 + Real.pi * (J * C) ^ 2 * (1 + 2 * A ^ 2))
  have hJC : 0 ≤ J * C := mul_nonneg hJ hC
  refine ⟨C₀, fun U z D η θ b hUo hU hD hηD hθ hb hb1 => ?_⟩
  have hUb : Bornology.IsBounded U := Metric.isBounded_ball.subset hU
  obtain ⟨h1, h2⟩ := isKilled_real (η := η) hb hb1 hUo (.inr ⟨hθ, hUb⟩)
  have hle : ∀ x y, x ≠ y → killedDensity U η b θ x y ≤ logKer C D (x - y) := by
    obtain ⟨ζ, e, hζ, hζη, he, he1, hk, -⟩ := exists_nonneg η hb hb1
    rw [← hk]
    exact hker ζ θ D e z U (isBorn hζ he he1) hθ hD
      (by rw [hζη]; exact hηD.trans (le_abs_self A)) hU
  refine ⟨h1.meas, ?_, fun x y hxy => (hle x y hxy).trans (ENNReal.ofReal_le_ofReal ?_),
    fun f hf u hu => ?_⟩
  · have hUm := hUo.measurableSet
    have m1 : MeasurableSet {q : Plane × Plane | q ∉ U ×ˢ U → killedDensity U η b θ q.1 q.2 = 0} :=
      (hUm.prod hUm).compl.imp (measurableSet_eq_fun h1.meas measurable_const)
    have m2 : MeasurableSet {q : Plane × Plane | q.1 ∉ U → killedDensity U η b θ q.1 q.2 = 0} :=
      (measurable_fst hUm).compl.imp (measurableSet_eq_fun h1.meas measurable_const)
    have k1 : ∀ᵐ x : Plane, ∀ᵐ y : Plane, x ∉ U → killedDensity U η b θ x y = 0 :=
      (Measure.ae_ae_comm (p := fun x y : Plane => x ∉ U → killedDensity U η b θ x y = 0) m2).2
        (.of_forall fun y => h2.ae_eq_zero_of_notMem h1 y)
    refine (Measure.ae_prod_iff_ae_ae m1).2 ?_
    filter_upwards [k1] with x hx
    filter_upwards [hx, h1.ae_eq_zero_of_notMem h2 x] with y i1 i2 hq
    by_cases hxU : x ∈ U
    · exact i2 fun hy => hq ⟨hxU, hy⟩
    · exact i1 hxU
  · have : 0 ≤ Real.posLog (D / ‖x - y‖) := Real.posLog_nonneg
    gcongr
    linarith
  · have hη0 : |(0 : ℝ)| ≤ |η| := by simp
    rcases hu with rfl | rfl
    · exact h1.bounds h2 hC hD (hJb C D hC hD) hJ hU (.inl rfl) hη0 le_rfl hηD hθ hle
        (by linarith) (by linarith) hf
        fun x => (integrable_killedGreen_iff h1.meas (h1.ae_ne_top x) f).2
    · exact h2.bounds h1 hC hD (hJb C D hC hD) hJ hU (.inr rfl) le_rfl hη0 hηD hθ
        (fun y x hxy => (hle x y hxy.symm).trans (logKer_sub_comm C D x y).le)
        (by linarith) (by linarith) hf fun y => rfl

end PlanarDrift
