module

public import PlanarDrift.Proofs.Residual.Tests.TimeConv

/-! The pieces of `∇(θ-Δ)⁻¹ φ` for a test function `φ` at the scale `τ`, for
`Residual.TestsDensity`, §11.1: the slice `j` with `2ʲτ ≤ 1` lives at the scale `2⁻ʲ` and has
size `τ² 2ʲ`; the part with the times `t ≤ 4⁻ᵐ`, `τ ≤ 2⁻ᵐ ≤ 2τ`, lives at the scale `2⁻ᵐ` and has
size `2⁻ᵐ`. -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.ResidualTests

open Kernels

theorem IsTestAt.compact' {τ : ℝ} {x : Plane} {φ : Plane → ℝ} (h : IsTestAt τ x φ) :
    HasCompactSupport φ :=
  (isCompact_closedBall x τ).of_isClosed_subset (isClosed_tsupport _)
    (h.support.trans ball_subset_closedBall)

theorem IsTestAt.bdd' {τ : ℝ} {x : Plane} {φ : Plane → ℝ} (h : IsTestAt τ x φ) : BddSmooth φ :=
  bddSmooth_of_compact h.contDiff (IsTestAt.compact' h)

theorem exists_slice_piece : ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (l : Fin 2) (τ : ℝ) (x : Plane)
    (φ : Plane → ℝ), 1 / 2 ≤ θ → 0 < τ → IsTestAt τ x φ → ∀ j : ℕ, 2 ^ j * τ ≤ 1 →
    ∀ i ≤ 10, ∀ y, ‖iteratedFDeriv ℝ i (tconv θ l (sliceTimes j) φ) y‖ ≤
      C * τ ^ 2 * 2 ^ j * ((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j / 4 * ‖y - x‖)) := by
  choose C0 h0 hC0 using fun n => exists_slice_bound n 0 (by omega)
  set C := ∑ i ∈ Finset.range 12, C0 i with hC
  have hCi : ∀ i ≤ 11, C0 i ≤ C := fun i hi =>
    Finset.single_le_sum (f := C0) (fun i _ => (h0 i).le) (Finset.mem_range.2 (by omega))
  have hCpos : 0 < C := (h0 0).trans_le (hCi 0 (by norm_num))
  set V := volume.real (ball (0 : Plane) 1) with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨C * Real.exp (1 / 4) * V, by positivity, fun θ l τ x φ hθ hτ h j hj i hi y => ?_⟩
  have w0 := isWeight_exp hθ
  have cS := contDiff_slab w0 (quarter_pow_pos j) (measurableSet_sliceTimes j) (sliceTimes_subset j)
  set g := pd l (slab (sliceTimes j) fun t => Real.exp (-(θ * t))) with hg
  have cg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_pd cS l
  have bg (n : ℕ) (z : Plane) : ‖iteratedFDeriv ℝ n g z‖ ≤
      C0 (n + 1) * ((2 : ℝ) ^ j) ^ (n + 1) * Real.exp (-(2 ^ j * ‖z‖ / 4)) := by
    refine (norm_iteratedFDeriv_pd_le cS l n z).trans ((hC0 (n + 1) _ w0 j z).trans_eq ?_)
    rw [mul_zero, pow_zero, div_one]
  have e : ∀ n w y, iteratedFDeriv ℝ n (fun y => φ w * g (y - w)) y =
      φ w • iteratedFDeriv ℝ n g (y - w) := by
    intro n w y
    rw [← iteratedFDeriv_comp_sub n w y]
    exact iteratedFDeriv_const_smul_apply' (a := φ w)
      ((cg.comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast le_top)).contDiffAt
  have hφc := h.contDiff.continuous
  have hF : SmoothFamily volume (fun w y => φ w * g (y - w)) (univ : Set Plane) := by
    refine ⟨fun w => contDiff_const.mul (cg.comp (contDiff_id.sub contDiff_const)),
      fun n y _ => ?_, fun n y _ => ⟨1, one_pos, fun w => ‖φ w‖ * (C0 (n + 1) * (2 ^ j) ^ (n + 1)),
        (hφc.integrable_of_hasCompactSupport (IsTestAt.compact' h)).norm.mul_const _,
        .of_forall fun w y _ => ?_⟩⟩
    · simp_rw [e]
      exact (hφc.smul ((cg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        (by fun_prop))).aestronglyMeasurable
    · rw [e, norm_smul]
      have := (h0 (n + 1)).le
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (bg n _).trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.2 (by simp; positivity)))
  have h1 := hF.iteratedFDeriv_integral isOpen_univ i (mem_univ y)
  rw [show tconv θ l (sliceTimes j) φ = fun y => ∫ w, φ w * g (y - w) from
    funext fun y => tconv_slice hθ l (IsTestAt.bdd' h) j y, h1]
  set M := C * (2 ^ j) ^ (i + 1) * (Real.exp (1 / 4) * Real.exp (-(2 ^ j / 4 * ‖y - x‖))) with hM
  have hM0 : 0 ≤ M := by positivity
  have h2 : ∀ w, ‖iteratedFDeriv ℝ i (fun y => φ w * g (y - w)) y‖ ≤
      (ball x τ).indicator (fun _ => M) w := by
    intro w
    rw [e, norm_smul]
    by_cases hw : w ∈ ball x τ
    · rw [indicator_of_mem hw]
      have h3 : ‖φ w‖ ≤ 1 := by simpa using h.bound 0 (by norm_num) w
      refine (mul_le_of_le_one_left (norm_nonneg _) h3).trans ((bg i _).trans ?_)
      have h4 : Real.exp (-(2 ^ j * ‖y - w‖ / 4)) ≤
          Real.exp (1 / 4) * Real.exp (-(2 ^ j / 4 * ‖y - x‖)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h5 : ‖y - x‖ ≤ ‖y - w‖ + τ := by
          have h6 := norm_sub_le_norm_sub_add_norm_sub y w x
          have h7 : ‖w - x‖ < τ := by simpa [dist_eq_norm] using hw
          linarith
        have h8 : 2 ^ j * ‖y - x‖ ≤ 2 ^ j * (‖y - w‖ + τ) := by gcongr
        linarith
      rw [hM]
      gcongr
      exact hCi (i + 1) (by omega)
    · rw [indicator_of_notMem hw, image_eq_zero_of_notMem_tsupport fun h' => hw (h.support h'),
        norm_zero, zero_mul]
  refine (norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_ball).2
    (integrableOn_const measure_ball_lt_top.ne)) (.of_forall h2)).trans_eq ?_
  have hvol : volume.real (ball x τ) = τ ^ 2 * V := by
    rw [measureReal_def, Measure.addHaar_ball _ _ hτ.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace, Fintype.card_fin]
    rfl
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, hvol, hM]
  ring

/-! ### The small times -/

private theorem small_time_integral {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) (Ioc 0 (T ^ 2)) ∧
      ∫ t in Ioc 0 (T ^ 2), t ^ (-(1 / 2) : ℝ) = 2 * T := by
  have h2 : (0 : ℝ) ≤ T ^ 2 := by positivity
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h2).1
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)), ?_⟩
  rw [← intervalIntegral.integral_of_le h2, integral_rpow (Or.inl (by norm_num)),
    show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hT.le,
    Real.zero_rpow (by norm_num)]
  ring

/-- The majorant of the gradient of the heat kernel for the small times. -/
private noncomputable def major (p : ℝ × Plane) : ℝ :=
  p.1 ^ (-(1 / 2) : ℝ) * heat (4 * p.1) p.2

private theorem integrable_major {T : ℝ} (hT : 0 < T) :
    Integrable major (timeSpace (Ioc 0 (T ^ 2))) ∧
      ∫ p, major p ∂timeSpace (Ioc 0 (T ^ 2)) = 2 * T := by
  obtain ⟨h1, h2⟩ := small_time_integral hT
  have hm : Measurable major :=
    (by fun_prop : Measurable fun p : ℝ × Plane => p.1 ^ (-(1 / 2) : ℝ)).mul
      (measurable_heat.comp (by fun_prop : Measurable fun p : ℝ × Plane => (4 * p.1, p.2)))
  have ht : ∀ t ∈ Ioc 0 (T ^ 2), (∫ z, major (t, z)) = t ^ (-(1 / 2) : ℝ) := fun t ht => by
    have ht0 : 0 < t := ht.1
    simp only [major]
    rw [integral_const_mul, integral_heat (by positivity), mul_one]
  have hi : Integrable major (timeSpace (Ioc 0 (T ^ 2))) := by
    rw [timeSpace, integrable_prod_iff hm.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      exact (integrable_heat (by positivity : 0 < 4 * t)).const_mul (t ^ (-(1 / 2) : ℝ))
    · refine h1.congr_fun (fun t ht' => ?_) measurableSet_Ioc
      have ht0 : 0 < t := ht'.1
      refine (ht t ht').symm.trans ?_
      congr 1; funext z
      exact (Real.norm_of_nonneg (mul_nonneg (by positivity)
        (heat_nonneg (by positivity) z))).symm
  refine ⟨hi, ?_⟩
  rw [timeSpace, integral_prod _ hi, setIntegral_congr_fun measurableSet_Ioc ht, h2]

private theorem phiKer_le : ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (l : Fin 2) (T t : ℝ) (z : Plane),
    1 / 2 ≤ θ → 0 < T → t ∈ Ioc 0 (T ^ 2) →
      ‖phiKer θ l (t, z)‖ ≤ C * Real.exp (-(‖z‖ / (4 * T))) * major (t, z) := by
  obtain ⟨C, hC, hb⟩ := exists_iteratedFDeriv_heat_le 1
  have hπ := Real.pi_pos
  refine ⟨C * Real.exp (1 / 4) * (16 * Real.pi), by positivity, fun θ l T t z hθ hT ht => ?_⟩
  have ht0 : 0 < t := ht.1
  have h1 : ‖pd l (heat t) z‖ ≤ C * t ^ (-(1 + 1 / 2) : ℝ) * Real.exp (-(‖z‖ ^ 2 / (8 * t))) := by
    have h2 := norm_iteratedFDeriv_pd_le (contDiff_heat t) l 0 z
    rw [norm_iteratedFDeriv_zero] at h2
    simpa using h2.trans (hb t z ht0)
  have h3 : Real.exp (-(‖z‖ ^ 2 / (8 * t))) ≤ Real.exp (1 / 4) * Real.exp (-(‖z‖ / (4 * T))) *
      Real.exp (-(‖z‖ ^ 2 / (4 * (4 * t)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 : ‖z‖ ^ 2 / (16 * T ^ 2) ≤ ‖z‖ ^ 2 / (16 * t) := by gcongr; exact ht.2
    have h5 : ‖z‖ ^ 2 / (16 * T ^ 2) - ‖z‖ / (4 * T) + 1 / 4 = (‖z‖ / (4 * T) - 1 / 2) ^ 2 := by
      field_simp; ring
    have h6 : ‖z‖ ^ 2 / (8 * t) = 2 * (‖z‖ ^ 2 / (16 * t)) := by field_simp; ring
    have h7 : ‖z‖ ^ 2 / (4 * (4 * t)) = ‖z‖ ^ 2 / (16 * t) := by ring
    rw [h6, h7]
    nlinarith [sq_nonneg (‖z‖ / (4 * T) - 1 / 2)]
  have h8 : t ^ (-(1 + 1 / 2) : ℝ) = t ^ (-(1 / 2) : ℝ) * t⁻¹ := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0]; norm_num
  have h9 : Real.exp (-(θ * t)) ≤ 1 := Real.exp_le_one_iff.2 (by simp; positivity)
  rw [phiKer, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_of_le_one_left (norm_nonneg _) h9).trans (h1.trans ?_)
  calc _ ≤ C * t ^ (-(1 + 1 / 2) : ℝ) * (Real.exp (1 / 4) * Real.exp (-(‖z‖ / (4 * T))) *
        Real.exp (-(‖z‖ ^ 2 / (4 * (4 * t))))) := by gcongr
    _ = _ := by
      rw [h8, major, heat]
      field_simp
      ring

theorem exists_small_piece : ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (l : Fin 2) (τ : ℝ) (x : Plane)
    (φ : Plane → ℝ), 1 / 2 ≤ θ → 0 < τ → IsTestAt τ x φ → ∀ m : ℕ, τ ≤ (1 / 2 : ℝ) ^ m →
    (1 / 2 : ℝ) ^ m ≤ 2 * τ →
    ∀ i ≤ 10, ∀ y, ‖iteratedFDeriv ℝ i (tconv θ l (Ioc 0 ((1 / 4 : ℝ) ^ m)) φ) y‖ ≤
      C * (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ i * Real.exp (-(2 ^ m / 4 * ‖y - x‖)) := by
  obtain ⟨C, hC, hK⟩ := phiKer_le
  refine ⟨2 ^ 11 * C * Real.exp (1 / 4), by positivity,
    fun θ l τ x φ hθ hτ h m h1 h2 i hi y => ?_⟩
  have hθ0 : 0 < θ := by linarith
  set T := (1 / 2 : ℝ) ^ m with hT
  have hT0 : 0 < T := by positivity
  have hT2 : (1 / 4 : ℝ) ^ m = T ^ 2 := by rw [hT, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hTi : (2 : ℝ) ^ m = T⁻¹ := by rw [hT, one_div, inv_pow, inv_inv]
  rw [hT2, hTi, iteratedFDeriv_tconv hθ0 l Ioc_subset_Ioi_self (IsTestAt.bdd' h)]
  obtain ⟨i1, i2⟩ := integrable_major hT0
  set M := C * (Real.exp (1 / 4) * Real.exp (-(T⁻¹ / 4 * ‖y - x‖))) * (2 ^ 10 * T⁻¹ ^ i) with hM
  have hle : ∀ᵐ p ∂timeSpace (Ioc 0 (T ^ 2)),
      ‖phiKer θ l p • iteratedFDeriv ℝ i φ (y - p.2)‖ ≤ M * major p := by
    have hae : ∀ᵐ p ∂timeSpace (Ioc 0 (T ^ 2)), p.1 ∈ Ioc 0 (T ^ 2) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with ⟨t, z⟩ ht
    have ht0 : 0 < t := ht.1
    have hmaj : 0 ≤ major (t, z) := mul_nonneg (by positivity) (heat_nonneg (by positivity) z)
    rw [norm_smul]
    by_cases hw : y - z ∈ tsupport φ
    · have h3 : ‖iteratedFDeriv ℝ i φ (y - z)‖ ≤ 2 ^ 10 * T⁻¹ ^ i := by
        have h4 := h.bound i hi (y - z)
        rw [← le_div_iff₀' (by positivity), one_div, ← inv_pow] at h4
        refine h4.trans ?_
        have h5 : τ⁻¹ ≤ 2 * T⁻¹ := by
          rw [inv_le_comm₀ hτ (by positivity), mul_inv, inv_inv]; linarith
        calc _ ≤ (2 * T⁻¹) ^ i := by gcongr
          _ = 2 ^ i * T⁻¹ ^ i := mul_pow _ _ _
          _ ≤ _ := by gcongr; norm_num
      have h6 : Real.exp (-(‖z‖ / (4 * T))) ≤
          Real.exp (1 / 4) * Real.exp (-(T⁻¹ / 4 * ‖y - x‖)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h7 : ‖y - x‖ ≤ ‖z‖ + T := by
          have h8 := h.support hw
          rw [mem_ball, dist_eq_norm] at h8
          have h9 := norm_add_le z (y - z - x)
          rw [show z + (y - z - x) = y - x by abel] at h9
          linarith
        have e1 : ‖z‖ / (4 * T) = T⁻¹ / 4 * ‖z‖ := by field_simp
        have e2 : T⁻¹ / 4 * (‖z‖ + T) = T⁻¹ / 4 * ‖z‖ + 1 / 4 := by field_simp
        have e3 : T⁻¹ / 4 * ‖y - x‖ ≤ T⁻¹ / 4 * (‖z‖ + T) := by gcongr
        rw [e1]; linarith
      calc _ ≤ C * Real.exp (-(‖z‖ / (4 * T))) * major (t, z) * (2 ^ 10 * T⁻¹ ^ i) :=
            mul_le_mul (hK θ l T t z hθ hT0 ht) h3 (norm_nonneg _) (by positivity)
        _ ≤ C * (Real.exp (1 / 4) * Real.exp (-(T⁻¹ / 4 * ‖y - x‖))) * major (t, z) *
            (2 ^ 10 * T⁻¹ ^ i) := by gcongr
        _ = _ := by rw [hM]; ring
    · have h3 : iteratedFDeriv ℝ i φ (y - z) = 0 := by
        by_contra h'
        exact hw (support_iteratedFDeriv_subset (𝕜 := ℝ) i h')
      rw [h3, norm_zero, mul_zero]
      positivity
  refine (norm_integral_le_of_norm_le (i1.const_mul M) hle).trans_eq ?_
  rw [integral_const_mul, i2, hM]
  ring

end PlanarDrift.ResidualTests
