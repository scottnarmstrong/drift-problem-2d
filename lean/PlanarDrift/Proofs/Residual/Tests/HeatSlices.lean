module

public import PlanarDrift.Proofs.Bg.Kernels.ExpDecay

/-! Integrals `∫_I a(t) heat t dt` of the heat kernel over a set `I` of times, §11.1: they are
smooth if `I` stays away from zero; the slices `t ∈ (4⁻ʲ, 4¹⁻ʲ]`, and `t > 1` for `j = 0`, live at
the scale `2⁻ʲ`; the integral over `t > ε` with `a(t) = e^{-θt}` is the convolution of `heat ε` with
the kernel of `(θ-Δ)⁻¹`, times `e^{-θε}`. The formulas `(1-Δ)⁻¹` and `(1-σΔ)⁻¹` with one time
variable replace the double integral of the paper: on gradients `𝓑⁻¹` is `(1-σΔ)⁻¹`, and
`(1-σΔ)⁻¹ - (1-Δ)⁻¹ = Δ((σ⁻¹-Δ)⁻¹ - (1-Δ)⁻¹)`. -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.ResidualTests

open Kernels

/-- The integral of the heat kernel over the times in `I` with the weight `a`. -/
@[expose] noncomputable def slab (I : Set ℝ) (a : ℝ → ℝ) (x : Plane) : ℝ :=
  ∫ t in I, a t * heat t x

/-- A weight which is continuous and at most `t^k e^{-t/2}`. -/
structure IsWeight (k : ℕ) (a : ℝ → ℝ) : Prop where
  cont : Continuous a
  bound : ∀ t, 0 < t → |a t| ≤ t ^ k * Real.exp (-(t / 2))

theorem pow_mul_exp_le' (k : ℕ) {t : ℝ} (ht : 0 < t) :
    t ^ k * Real.exp (-(t / 2)) ≤ 4 ^ k * k.factorial * Real.exp (-(1 / 4 * t)) := by
  have h1 := Real.pow_div_factorial_le_exp (t / 4) (by positivity) k
  rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h1
  calc _ ≤ Real.exp (t / 4) * k.factorial * 4 ^ k * Real.exp (-(t / 2)) := by gcongr
    _ = 4 ^ k * k.factorial * (Real.exp (t / 4) * Real.exp (-(t / 2))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem iteratedFDeriv_weight_mul_heat (a : ℝ → ℝ) (t : ℝ) (n : ℕ) (x : Plane) :
    iteratedFDeriv ℝ n (fun y => a t * heat t y) x = a t • iteratedFDeriv ℝ n (heat t) x :=
  iteratedFDeriv_const_smul_apply' (a := a t)
    ((contDiff_heat t).of_le (by exact_mod_cast le_top)).contDiffAt

variable {k : ℕ} {a : ℝ → ℝ} {I : Set ℝ} {ε : ℝ}

theorem smoothFamily_slab (ha : IsWeight k a) (hε : 0 < ε) (hI : MeasurableSet I)
    (hIε : I ⊆ Ioi ε) :
    SmoothFamily (volume.restrict I) (fun t x => a t * heat t x) (univ : Set Plane) where
  contDiff t := contDiff_const.mul (contDiff_heat t)
  meas n x _ := by
    simp_rw [iteratedFDeriv_weight_mul_heat]
    exact (ha.cont.continuousOn.smul ((continuousOn_iteratedFDeriv_heat n x).mono
      fun t ht => hε.trans (hIε ht))).aestronglyMeasurable hI
  bound n x _ := by
    obtain ⟨C, hC, hb⟩ := exists_iteratedFDeriv_heat_le n
    refine ⟨1, one_pos, fun t => 4 ^ k * k.factorial * Real.exp (-(1 / 4 * t)) *
      (C * ε ^ (-(1 + (n : ℝ) / 2))), (((integrableOn_exp_neg_mul_Ioi (by norm_num)).mono_set
        fun t ht => hε.trans (hIε ht)).const_mul _).mul_const _, ?_⟩
    filter_upwards [ae_restrict_mem hI] with t ht y _
    have hεt : ε < t := hIε ht
    have ht0 : 0 < t := hε.trans hεt
    rw [iteratedFDeriv_weight_mul_heat, norm_smul]
    refine mul_le_mul ((ha.bound t ht0).trans (pow_mul_exp_le' k ht0)) ((hb t y ht0).trans ?_)
      (norm_nonneg _) (by positivity)
    calc _ ≤ C * t ^ (-(1 + (n : ℝ) / 2)) * 1 := by
          gcongr
          exact Real.exp_le_one_iff.2 (by simp; positivity)
      _ ≤ _ := by
          rw [mul_one]
          gcongr ?_ * ?_
          exact Real.rpow_le_rpow_of_nonpos hε hεt.le (by
            have := n.cast_nonneg (α := ℝ); linarith)

theorem contDiff_slab (ha : IsWeight k a) (hε : 0 < ε) (hI : MeasurableSet I) (hIε : I ⊆ Ioi ε) :
    ContDiff ℝ (⊤ : ℕ∞) (slab I a) :=
  contDiffOn_univ.1 ((smoothFamily_slab ha hε hI hIε).contDiffOn isOpen_univ)

theorem integrableOn_slab (ha : IsWeight k a) (hε : 0 < ε) (hI : MeasurableSet I)
    (hIε : I ⊆ Ioi ε) (x : Plane) : IntegrableOn (fun t => a t * heat t x) I := by
  have h := (smoothFamily_slab ha hε hI hIε).integrable 0 (mem_univ x)
  have h1 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Plane) ℝ 0).integrable_comp h
  simp only [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_zero_apply] at h1
  exact h1

/-- The bound of a derivative by an integral over the times. -/
theorem norm_iteratedFDeriv_slab_le (ha : IsWeight k a) (hε : 0 < ε) (hI : MeasurableSet I)
    (hIε : I ⊆ Ioi ε) (n : ℕ) (x : Plane) {g : ℝ → ℝ} (hg : IntegrableOn g I)
    (h : ∀ t ∈ I, t ^ k * Real.exp (-(t / 2)) * ‖iteratedFDeriv ℝ n (heat t) x‖ ≤ g t) :
    ‖iteratedFDeriv ℝ n (slab I a) x‖ ≤ ∫ t in I, g t := by
  have h1 := (smoothFamily_slab ha hε hI hIε).iteratedFDeriv_integral isOpen_univ n (mem_univ x)
  refine (congrArg norm h1).trans_le (norm_integral_le_of_norm_le hg ?_)
  filter_upwards [ae_restrict_mem hI] with t ht
  rw [iteratedFDeriv_weight_mul_heat, norm_smul]
  refine le_trans ?_ (h t ht)
  gcongr
  exact ha.bound t (hε.trans (hIε ht))

/-! ### The slices -/

/-- The times of the slice `j`. -/
@[expose] def sliceTimes : ℕ → Set ℝ
  | 0 => Ioi 1
  | j + 1 => Ioc ((1 / 4 : ℝ) ^ (j + 1)) ((1 / 4 : ℝ) ^ j)

theorem measurableSet_sliceTimes (j : ℕ) : MeasurableSet (sliceTimes j) := by
  cases j
  · exact measurableSet_Ioi
  · exact measurableSet_Ioc

theorem sliceTimes_subset (j : ℕ) : sliceTimes j ⊆ Ioi ((1 / 4 : ℝ) ^ j) := by
  cases j
  · simp [sliceTimes]
  · exact fun t ht => ht.1

theorem quarter_pow_pos (j : ℕ) : (0 : ℝ) < (1 / 4 : ℝ) ^ j := by positivity

/-- The slices live at the scale `2⁻ʲ`. -/
theorem exists_slice_bound (n k : ℕ) (hk : 2 * k ≤ n + 2) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ → ℝ, IsWeight k a → ∀ (j : ℕ) (x : Plane),
      ‖iteratedFDeriv ℝ n (slab (sliceTimes j) a) x‖ ≤
        C * (((2 : ℝ) ^ j) ^ n / ((2 : ℝ) ^ j) ^ (2 * k)) * Real.exp (-(2 ^ j * ‖x‖ / 4)) := by
  obtain ⟨C, hC, hb⟩ := exists_iteratedFDeriv_heat_le n
  have hk' : (k : ℝ) - (1 + (n : ℝ) / 2) ≤ 0 := by
    have : (2 * k : ℝ) ≤ n + 2 := by exact_mod_cast hk
    linarith
  have hpow : ∀ t : ℝ, 0 < t → t ^ k * t ^ (-(1 + (n : ℝ) / 2)) =
      t ^ ((k : ℝ) - (1 + (n : ℝ) / 2)) :=
    fun t ht => by rw [← Real.rpow_natCast, ← Real.rpow_add ht, sub_eq_add_neg]
  refine ⟨4 * Real.exp 1 * C, by positivity, fun a ha j x => ?_⟩
  rcases j with _ | j
  · -- long times
    have hg : IntegrableOn (fun t : ℝ => C * Real.exp (-(‖x‖ / 4)) * Real.exp (-(1 / 4 * t)))
        (sliceTimes 0) := ((integrableOn_exp_neg_mul_Ioi (by norm_num)).mono_set
          (Ioi_subset_Ioi zero_le_one)).const_mul _
    refine (norm_iteratedFDeriv_slab_le ha (quarter_pow_pos 0) (measurableSet_sliceTimes 0)
      (sliceTimes_subset 0) n x hg fun t ht => ?_).trans ?_
    · have ht1 : 1 < t := ht
      have ht0 : 0 < t := by linarith
      have h1 : t ^ k * t ^ (-(1 + (n : ℝ) / 2)) ≤ 1 := by
        rw [hpow t ht0]; exact Real.rpow_le_one_of_one_le_of_nonpos ht1.le hk'
      have h2 : Real.exp (-(t / 2)) * Real.exp (-(‖x‖ ^ 2 / (8 * t))) ≤
          Real.exp (-(‖x‖ / 4)) * Real.exp (-(1 / 4 * t)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have : ‖x‖ / 4 ≤ t / 4 + ‖x‖ ^ 2 / (8 * t) := by
          have e : t / 4 + ‖x‖ ^ 2 / (8 * t) - ‖x‖ / 4 =
              ((t - ‖x‖ / 2) ^ 2 + ‖x‖ ^ 2 / 4) / (4 * t) := by field_simp; ring
          have : 0 ≤ ((t - ‖x‖ / 2) ^ 2 + ‖x‖ ^ 2 / 4) / (4 * t) := by positivity
          linarith
        linarith
      calc _ ≤ t ^ k * Real.exp (-(t / 2)) * (C * t ^ (-(1 + (n : ℝ) / 2)) *
            Real.exp (-(‖x‖ ^ 2 / (8 * t)))) := by gcongr; exact hb t x ht0
        _ = C * (t ^ k * t ^ (-(1 + (n : ℝ) / 2))) * (Real.exp (-(t / 2)) *
            Real.exp (-(‖x‖ ^ 2 / (8 * t)))) := by ring
        _ ≤ C * 1 * (Real.exp (-(‖x‖ / 4)) * Real.exp (-(1 / 4 * t))) := by gcongr
        _ = _ := by ring
    · rw [integral_const_mul]
      have h3 : ∫ t in sliceTimes 0, Real.exp (-(1 / 4 * t)) ≤ 4 := by
        refine (setIntegral_mono_set (integrableOn_exp_neg_mul_Ioi (by norm_num))
          (.of_forall fun t => (Real.exp_pos _).le)
          (Ioi_subset_Ioi zero_le_one).eventuallyLE).trans_eq ?_
        rw [integral_exp_neg_mul_Ioi (by norm_num)]; norm_num
      have h4 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      simp only [pow_zero, one_pow, div_one, mul_one, one_mul]
      calc _ ≤ C * Real.exp (-(‖x‖ / 4)) * (4 * Real.exp 1) := by
            gcongr; linarith
        _ = _ := by ring
  · -- short times
    set T := (1 / 4 : ℝ) ^ (j + 1) with hT
    have hT0 : 0 < T := quarter_pow_pos _
    set D := (2 : ℝ) ^ (j + 1) with hD
    have hD0 : 0 < D := by positivity
    have hTD : T = (D ^ 2)⁻¹ := by
      rw [hT, hD, ← pow_mul, mul_comm, pow_mul, one_div, inv_pow]; norm_num
    have e4 : (1 / 4 : ℝ) ^ j = 4 * T := by rw [hT, pow_succ]; ring
    have hI : sliceTimes (j + 1) = Ioc T (4 * T) := by rw [← e4]; rfl
    set M := C * T ^ ((k : ℝ) - (1 + (n : ℝ) / 2)) * (Real.exp 1 * Real.exp (-(D * ‖x‖ / 4)))
      with hM
    have hfin : volume (sliceTimes (j + 1)) ≠ ⊤ := by rw [hI]; simp
    refine (norm_iteratedFDeriv_slab_le ha (quarter_pow_pos (j + 1))
      (measurableSet_sliceTimes (j + 1)) (sliceTimes_subset (j + 1)) n x (g := fun _ => M)
      (integrableOn_const hfin) fun t ht => ?_).trans ?_
    · rw [hI] at ht
      have ht0 : 0 < t := hT0.trans ht.1
      have h1 : t ^ k * t ^ (-(1 + (n : ℝ) / 2)) ≤ T ^ ((k : ℝ) - (1 + (n : ℝ) / 2)) := by
        rw [hpow t ht0]; exact Real.rpow_le_rpow_of_nonpos hT0 ht.1.le hk'
      have h2 : Real.exp (-(‖x‖ ^ 2 / (8 * t))) ≤ Real.exp 1 * Real.exp (-(D * ‖x‖ / 4)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h3 : (D * ‖x‖) ^ 2 / 32 ≤ ‖x‖ ^ 2 / (8 * t) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have h4 : D ^ 2 * t ≤ 4 := by
            have := ht.2
            rw [hTD, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at this
            linarith
          calc _ = 8 * ‖x‖ ^ 2 * (D ^ 2 * t) := by ring
            _ ≤ 8 * ‖x‖ ^ 2 * 4 := by gcongr
            _ = _ := by ring
        nlinarith [sq_nonneg (D * ‖x‖ - 4)]
      have h5 : Real.exp (-(t / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      calc _ ≤ t ^ k * Real.exp (-(t / 2)) * (C * t ^ (-(1 + (n : ℝ) / 2)) *
            Real.exp (-(‖x‖ ^ 2 / (8 * t)))) := by gcongr; exact hb t x ht0
        _ = Real.exp (-(t / 2)) * (C * (t ^ k * t ^ (-(1 + (n : ℝ) / 2))) *
            Real.exp (-(‖x‖ ^ 2 / (8 * t)))) := by ring
        _ ≤ 1 * (C * T ^ ((k : ℝ) - (1 + (n : ℝ) / 2)) *
            (Real.exp 1 * Real.exp (-(D * ‖x‖ / 4)))) := by gcongr
        _ = _ := by rw [hM, one_mul]
    · have hvol : volume.real (sliceTimes (j + 1)) = 3 * T := by
        rw [hI, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
      rw [setIntegral_const, hvol, smul_eq_mul, hM]
      have h6 : T * T ^ ((k : ℝ) - (1 + (n : ℝ) / 2)) = D ^ n / D ^ (2 * k) := by
        have h7 : T = D ^ (-2 : ℝ) := by
          rw [hTD, Real.rpow_neg hD0.le, Real.rpow_two]
        nth_rewrite 1 [← Real.rpow_one T]
        rw [← Real.rpow_add hT0, h7, ← Real.rpow_mul hD0.le, ← Real.rpow_natCast,
          ← Real.rpow_natCast, ← Real.rpow_sub hD0]
        congr 1
        push_cast; ring
      calc _ = 3 * C * (T * T ^ ((k : ℝ) - (1 + (n : ℝ) / 2))) *
            (Real.exp 1 * Real.exp (-(D * ‖x‖ / 4))) := by ring
        _ ≤ 4 * C * (D ^ n / D ^ (2 * k)) * (Real.exp 1 * Real.exp (-(D * ‖x‖ / 4))) := by
          rw [h6]; gcongr; norm_num
        _ = _ := by ring

/-- The first slices together are the integral over the times `t > 4⁻ᴶ`. -/
theorem sum_slices (ha : IsWeight k a) (J : ℕ) (x : Plane) :
    ∑ j ∈ Finset.range (J + 1), slab (sliceTimes j) a x = slab (Ioi ((1 / 4 : ℝ) ^ J)) a x := by
  induction J with
  | zero => simp [sliceTimes]
  | succ J ih =>
    have hle : (1 / 4 : ℝ) ^ (J + 1) ≤ (1 / 4 : ℝ) ^ J :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ J)
    have h1 := integrableOn_slab ha (quarter_pow_pos (J + 1)) (measurableSet_sliceTimes (J + 1))
      (sliceTimes_subset (J + 1)) x
    have h2 := integrableOn_slab ha (quarter_pow_pos J) measurableSet_Ioi Subset.rfl x
    rw [Finset.sum_range_succ, ih, ← Ioc_union_Ioi_eq_Ioi hle]
    exact (add_comm _ _).trans (setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      h1 h2).symm

/-! ### The kernels of the resolvents -/

theorem isWeight_exp {θ : ℝ} (hθ : 1 / 2 ≤ θ) : IsWeight 0 fun t => Real.exp (-(θ * t)) where
  cont := by fun_prop
  bound t ht := by
    rw [abs_of_pos (Real.exp_pos _), pow_zero, one_mul]
    exact Real.exp_le_exp.2 (by nlinarith)

/-- The weight `e^{-θt} - e^{-t}` is of order `t`. -/
theorem isWeight_sub {θ : ℝ} (hθ : θ ∈ Icc (1 / 2 : ℝ) 2) :
    IsWeight 1 fun t => Real.exp (-(θ * t)) - Real.exp (-(1 * t)) where
  cont := by fun_prop
  bound t ht := by
    have key : ∀ p q : ℝ, 1 / 2 ≤ p → p ≤ q → q ≤ p + 1 →
        |Real.exp (-(p * t)) - Real.exp (-(q * t))| ≤ t ^ 1 * Real.exp (-(t / 2)) := by
      intro p q hp hpq hq
      have h1 : Real.exp (-(q * t)) = Real.exp (-(p * t)) * Real.exp (-((q - p) * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 := Real.add_one_le_exp (-((q - p) * t))
      have h3 : Real.exp (-((q - p) * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h4 : Real.exp (-(p * t)) ≤ Real.exp (-(t / 2)) := Real.exp_le_exp.2 (by nlinarith)
      rw [h1, ← mul_one_sub, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)), pow_one,
        mul_comm t]
      exact mul_le_mul h4 (by nlinarith) (by linarith) (Real.exp_pos _).le
    rcases le_total θ 1 with h | h
    · exact key θ 1 hθ.1 h (by linarith [hθ.1])
    · rw [abs_sub_comm]; exact key 1 θ (by norm_num) h (by linarith [hθ.2])

theorem slab_exp_eq {θ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (x : Plane) :
    slab (Ioi ε) (fun t => Real.exp (-(θ * t))) x =
      Real.exp (-(θ * ε)) * kconv θ (heat ε) x := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, ‖heat ε y‖ ≤ M := by
    refine ⟨(4 * Real.pi * ε)⁻¹, fun y => ?_⟩
    have := Real.pi_pos
    rw [Real.norm_of_nonneg (heat_nonneg hε y)]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by simp; positivity))
  have h1 := (integral_yukawa_mul hθ (w := fun z => heat ε (x - z))
    ((continuous_heat ε).comp (by fun_prop)).aestronglyMeasurable (.of_forall fun z => hM _)).2
  have h2 : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-(θ * t)) * ∫ z, heat t z * heat ε (x - z) =
      Real.exp (-(θ * t)) * heat (t + ε) x := fun t ht => by
    rw [add_comm t ε, ← integral_heat_mul_heat hε ht x]
    simp only [mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi h2] at h1
  have h3 := (measurePreserving_add_right volume ε).setIntegral_preimage_emb
    (measurableEmbedding_addRight ε) (fun t => Real.exp (-(θ * t)) * heat t x) (Ioi ε)
  rw [preimage_add_const_Ioi, sub_self] at h3
  rw [kconv, h1, ← integral_const_mul, slab, ← h3]
  congr 1; ext t
  rw [← mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem uDecay_heat (hε : 0 < ε) (x : Plane) :
    UDecay (3 / 10) fun _ : Unit => fun y => heat ε (y - x) where
  contDiff _ := (contDiff_heat ε).comp (contDiff_id.sub contDiff_const)
  bound n := by
    obtain ⟨C, hC, hb⟩ := exists_iteratedFDeriv_heat_le n
    refine ⟨C * ε ^ (-(1 + (n : ℝ) / 2)) * (Real.exp ε * Real.exp (3 / 10 * ‖x‖)), by positivity,
      fun _ y => ?_⟩
    rw [iteratedFDeriv_comp_sub, mul_assoc]
    refine (hb ε (y - x) hε).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x
    have h2 : 3 / 10 * ‖y - x‖ ≤ ε + ‖y - x‖ ^ 2 / (8 * ε) := by
      have e : ε + ‖y - x‖ ^ 2 / (8 * ε) - 3 / 10 * ‖y - x‖ =
          ((ε - 3 / 20 * ‖y - x‖) ^ 2 + 41 / 400 * ‖y - x‖ ^ 2) / ε := by field_simp; ring
      have : 0 ≤ ((ε - 3 / 20 * ‖y - x‖) ^ 2 + 41 / 400 * ‖y - x‖ ^ 2) / ε := by positivity
      linarith
    linarith

end PlanarDrift.ResidualTests
