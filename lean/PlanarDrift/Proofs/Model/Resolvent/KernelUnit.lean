module

public import PlanarDrift.Proofs.Model.Resolvent.Weight
import PlanarDrift.Proofs.Model.Gauge.Weights

/-! The bound of the kernel of `(θ+𝓛)⁻¹` if `θ + 16η² = 1`, §5.1, for `Resolvent.Kernel`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Res

variable {η θ : ℝ} {b : Plane → Plane}

theorem IsBase.eta_le_quarter (hB : IsBase η 1 b) : η ≤ 1 / 4 := by
  simpa using hB.eta_le

private theorem ae_ne_point (x : Plane) : ∀ᵐ z : Plane, z ≠ x := volume.ae_ne x

/-- The first series at the length one. -/
theorem exists_bornDensity_le : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (η : ℝ) (b : Plane → Plane),
    IsBase η 1 b → ∀ x y, x ≠ y → bornDensity η b 1 x y ≤
      ENNReal.ofReal (K * logSize (x - y) * Real.exp (-(c * ‖x - y‖))) := by
  obtain ⟨c, hc, hc8, hg⟩ := exists_grad_weight
  obtain ⟨C, hC, hgr⟩ := exists_gradient_le
  set C₀ : ℝ := (4 * Real.pi)⁻¹ * 28 with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  have hY : ∀ v : Plane, v ≠ 0 → yukawa 1 v ≤ C₀ * logSize v * Real.exp (-(1 / 2 * ‖v‖)) := by
    intro v hv
    have h := Kernels.yukawa_le one_pos hv
    rw [Real.sqrt_one, one_mul] at h
    rwa [one_div, inv_mul_eq_div]
  -- the two integrals in Young's inequality
  have f1 : ∫⁻ v, (‖yukawa 1 v‖ₑ * expWeight c v) ^ (3 : ℝ) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lintegral_logSize_rpow_lt_top (c := 3 / 8)
      (C := C₀) (p := 3) (by norm_num) (by norm_num) (by norm_num))
    filter_upwards [Kernels.ae_ne_zero] with v hv
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [expWeight, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      Real.norm_of_nonneg (Kernels.yukawa_nonneg _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ C₀ * logSize v * Real.exp (-(1 / 2 * ‖v‖)) * Real.exp (1 / 8 * ‖v‖) :=
          mul_le_mul (hY v hv) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc8
            (norm_nonneg _))) (Real.exp_pos _).le ((Kernels.yukawa_nonneg _ _).trans (hY v hv))
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have f2 : ∫⁻ v, (ENNReal.ofReal (1 / 4 * ‖∇ (yukawa 1) v‖) * expWeight c v) ^ (3 / 2 : ℝ)
      < ∞ := by
    have e : (ENNReal.ofReal (3 / 2)).toReal = 3 / 2 := ENNReal.toReal_ofReal (by norm_num)
    have hm : AEStronglyMeasurable
        (fun v : Plane => ‖∇ (yukawa 1) v‖ * Real.exp (c * ‖v‖)) volume :=
      ((measurable_gradient_yukawa 1).norm.mul (by fun_prop)).aestronglyMeasurable
    have hL : MemLp (fun v : Plane => ‖∇ (yukawa 1) v‖ * Real.exp (c * ‖v‖))
        (ENNReal.ofReal (3 / 2)) volume := by
      refine Kernels.memLp_of_le_radial (C := C) (a := 1) (c := 3 / 8) hm (by norm_num)
        (by positivity) ENNReal.ofReal_ne_top (by rw [e]; norm_num) ?_
      filter_upwards [Kernels.ae_ne_zero] with v hv
      rw [Real.norm_of_nonneg (by positivity)]
      have h := hgr 1 v one_pos hv
      rw [Real.sqrt_one, one_mul] at h
      calc _ ≤ C / ‖v‖ * Real.exp (-(‖v‖ / 2)) * Real.exp (1 / 8 * ‖v‖) :=
            mul_le_mul h (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc8 (norm_nonneg _)))
              (Real.exp_pos _).le ((norm_nonneg _).trans h)
        _ = _ := by
          rw [mul_assoc, ← Real.exp_add, Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]
          congr 4; ring
    have := hL.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) ENNReal.ofReal_ne_top hm,
      e] at this
    refine lt_of_le_of_lt (lintegral_mono fun v => ?_) this
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have h0 := norm_nonneg (∇ (yukawa 1) v)
    have h1 := (Real.exp_pos (c * ‖v‖)).le
    rw [expWeight, ← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) h0),
      Real.norm_of_nonneg (mul_nonneg h0 h1)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h0 (by norm_num)) h1)
  set M := (∫⁻ v, (‖yukawa 1 v‖ₑ * expWeight c v) ^ (3 : ℝ)) +
    ∫⁻ v, (ENNReal.ofReal (1 / 4 * ‖∇ (yukawa 1) v‖) * expWeight c v) ^ (3 / 2 : ℝ) with hM
  have hMt : M ≠ ∞ := (ENNReal.add_lt_top.2 ⟨f1, f2⟩).ne
  refine ⟨C₀ + 2 * M.toReal, c, by positivity, hc, fun η b hB x y hxy => ?_⟩
  have hη := hB.eta_le_quarter
  have hη0 := hB.eta_nonneg
  have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hterm := bornTerm_succ_weight_le hB hc.le (M := M) (q := ENNReal.ofReal (1 / 2)) ?_ ?_
  · have hv : x - y ≠ 0 := sub_ne_zero.2 hxy
    set v := x - y with hvd
    have hE := Real.exp_pos (-(c * ‖v‖))
    have h1 : ∀ n, |bornTerm η b 1 (n + 1) x y| ≤
        M.toReal * Real.exp (-(c * ‖v‖)) * (1 / 2) ^ n := by
      intro n
      have h := hterm n x y
      rw [expWeight, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_toReal hMt, ← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_mul hM0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
      have h2 : Real.exp (c * ‖v‖) * Real.exp (-(c * ‖v‖)) = 1 := by
        rw [← Real.exp_add]; simp
      calc |bornTerm η b 1 (n + 1) x y| = |bornTerm η b 1 (n + 1) x y| *
            (Real.exp (c * ‖v‖) * Real.exp (-(c * ‖v‖))) := by rw [h2, mul_one]
        _ = (‖bornTerm η b 1 (n + 1) x y‖ * Real.exp (c * ‖v‖)) * Real.exp (-(c * ‖v‖)) := by
            rw [Real.norm_eq_abs]; ring
        _ ≤ (M.toReal * (1 / 2) ^ n) * Real.exp (-(c * ‖v‖)) :=
            mul_le_mul_of_nonneg_right h hE.le
        _ = _ := by ring
    refine ENNReal.ofReal_le_ofReal ?_
    rw [(summable_bornTerm hB x y).tsum_eq_zero_add]
    have hs : HasSum (fun n : ℕ => M.toReal * Real.exp (-(c * ‖v‖)) * (1 / 2) ^ n)
        (M.toReal * Real.exp (-(c * ‖v‖)) * 2) := hasSum_geometric_two.mul_left _
    have h3 := (le_abs_self _).trans
      (tsum_of_norm_bounded (f := fun n => bornTerm η b 1 (n + 1) x y) hs h1)
    have h4 : bornTerm η b 1 0 x y ≤ C₀ * logSize v * Real.exp (-(c * ‖v‖)) := by
      refine (hY v hv).trans (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg hC₀0.le (zero_le_one.trans (one_le_logSize v))))
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
        (hc8.trans (by norm_num)) (norm_nonneg _)))
    calc _ ≤ C₀ * logSize v * Real.exp (-(c * ‖v‖)) + M.toReal * Real.exp (-(c * ‖v‖)) * 2 :=
          add_le_add h4 h3
      _ ≤ C₀ * logSize v * Real.exp (-(c * ‖v‖)) +
          M.toReal * Real.exp (-(c * ‖v‖)) * 2 * logSize v := by
          refine add_le_add le_rfl ?_
          exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg hM0 hE.le) zero_le_two)
            (one_le_logSize v)
      _ = _ := by ring
  · intro x y
    refine (lintegral_mono fun z => ?_).trans (lintegral_mul_le_young
      (f := fun v => ‖yukawa 1 v‖ₑ * expWeight c v)
      (g := fun v => ENNReal.ofReal (1 / 4 * ‖∇ (yukawa 1) v‖) * expWeight c v)
      ((measurable_yukawa 1).enorm.mul (measurable_expWeight c)) x y)
    exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hη (norm_nonneg _))) _) _
  · have h := hg 1 c one_pos hc.le (by simp)
    rw [Real.sqrt_one, div_one] at h
    calc _ = ∫⁻ v, ENNReal.ofReal (η * (‖∇ (yukawa 1) v‖ * Real.exp (c * ‖v‖))) := by
          refine lintegral_congr fun v => ?_
          rw [expWeight, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ = ENNReal.ofReal (η * ∫ v, ‖∇ (yukawa 1) v‖ * Real.exp (c * ‖v‖)) := by
          rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (h.1.const_mul η)
            (.of_forall fun v => by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ ∫ v, ‖∇ (yukawa 1) v‖ * Real.exp (c * ‖v‖) :=
            integral_nonneg fun v => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
          exact (mul_le_mul hη h.2 this (by norm_num)).trans_eq (by norm_num)

/-- The kernel at every `θ` with `θ + 16η² = 1`. -/
theorem exists_greenDensity_le {θ₀ : ℝ} (hθ₀ : 0 < θ₀) : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (η θ : ℝ) (b : Plane → Plane), IsData η θ b → θ + 16 * η ^ 2 = 1 → θ₀ ≤ θ →
    ∀ x y, x ≠ y → greenDensity η b θ x y ≤
      ENNReal.ofReal (K * logSize (x - y) * Real.exp (-(c * ‖x - y‖))) := by
  obtain ⟨K, c, hK, hc, hS⟩ := exists_bornDensity_le
  set K₂ := ∫ v : Plane, K * (‖v‖ + 1) * Real.exp (-(c / 2 * ‖v‖)) with hK₂
  have hK₂i : Integrable fun v : Plane => K * (‖v‖ + 1) * Real.exp (-(c / 2 * ‖v‖)) := by
    have h := ((integrable_norm_mul_exp_neg (c := c / 2) (by positivity)).add
      (GaugeLemmas.integrable_exp (a := c / 2) (by positivity))).const_mul K
    refine h.congr (.of_forall fun v => ?_)
    simp only [Pi.add_apply]; ring
  have hK₂0 : 0 ≤ K₂ := integral_nonneg fun v => by positivity
  set κ := min (c / 2) (θ₀ / (2 * (K₂ + 1))) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκc : κ ≤ c / 2 := min_le_left _ _
  have hκK : κ * K₂ ≤ θ₀ / 2 := by
    calc κ * K₂ ≤ θ₀ / (2 * (K₂ + 1)) * (K₂ + 1) :=
          mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one) hK₂0
            (div_nonneg hθ₀.le (mul_nonneg zero_le_two (add_nonneg hK₂0 zero_le_one)))
      _ = _ := by
          rw [← div_div, div_mul_cancel₀ _ (ne_of_gt (add_pos_of_nonneg_of_pos hK₂0 one_pos))]
  set M := ∫⁻ v, ENNReal.ofReal (K * logSize v * Real.exp (-(c / 2 * ‖v‖))) ^ (2 : ℝ) with hM
  have hMt : M ≠ ∞ := (lintegral_logSize_rpow_lt_top (by positivity) (by norm_num)
    (by norm_num)).ne
  refine ⟨K + 2 * M.toReal * (2 / θ₀), κ, by positivity, hκ0, fun η θ b hD e1 hθ x y hxy => ?_⟩
  have hB := hD.isBase
  have hB1 : IsBase η 1 b := e1 ▸ hB
  have hm0 : 0 ≤ 16 * η ^ 2 := by positivity
  have hm1 : 16 * η ^ 2 ≤ 1 - θ₀ := by linarith only [e1, hθ]
  set P : Plane → ℝ≥0∞ := fun v => ENNReal.ofReal (K * logSize v * Real.exp (-(c / 2 * ‖v‖)))
    with hP
  have hPm : Measurable P :=
    ((measurable_logSize.const_mul K).mul (by fun_prop)).ennreal_ofReal
  have hβm := measurable_bornDensity hB
  have hWm := measurable_expWeight κ
  have hβ : ∀ x y, x ≠ y →
      bornDensity η b (θ + 16 * η ^ 2) x y * expWeight κ (x - y) ≤ P (x - y) := by
    intro x y hxy
    rw [e1]
    refine (mul_le_mul_left (hS η b hB1 x y hxy) _).trans ?_
    have h0 := one_le_logSize (x - y)
    rw [expWeight, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (mul_nonneg hK.le (zero_le_one.trans h0)))
    linarith only [mul_le_mul_of_nonneg_right hκc (norm_nonneg (x - y))]
  have hmass : ∀ x, ∫⁻ z, bornDensity η b (θ + 16 * η ^ 2) x z * expWeight κ (x - z) ≤
      ENNReal.ofReal (1 + κ * K₂) := by
    intro x
    have hpt : ∀ᵐ z, bornDensity η b (θ + 16 * η ^ 2) x z * expWeight κ (x - z) ≤
        bornDensity η b (θ + 16 * η ^ 2) x z + ENNReal.ofReal (κ * (K * (‖x - z‖ + 1) *
          Real.exp (-(c / 2 * ‖x - z‖)))) := by
      filter_upwards [ae_ne_point x, bornKer_nonneg_ae hB1 x] with z hz hs
      have h1 := hS η b hB1 x z hz.symm
      have h0 := one_le_logSize (x - z)
      rw [e1]
      have hL0 : 0 ≤ K * logSize (x - z) := mul_nonneg hK.le (zero_le_one.trans h0)
      rw [bornDensity, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL0 (Real.exp_pos _).le)] at h1
      change 0 ≤ ∑' n, bornTerm η b 1 n x z at hs
      rw [bornDensity, expWeight, ← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_add hs
        (mul_nonneg hκ0.le (mul_nonneg (mul_nonneg hK.le
          (add_nonneg (norm_nonneg _) zero_le_one)) (Real.exp_pos _).le))]
      refine ENNReal.ofReal_le_ofReal ?_
      set s := ∑' n, bornTerm η b 1 n x z
      set v := x - z
      have hκv : 0 ≤ κ * ‖v‖ := mul_nonneg hκ0.le (norm_nonneg v)
      calc s * Real.exp (κ * ‖v‖) ≤ s * (1 + κ * ‖v‖ * Real.exp (κ * ‖v‖)) :=
            mul_le_mul_of_nonneg_left exp_le_one_add hs
        _ = s + s * (κ * ‖v‖ * Real.exp (κ * ‖v‖)) := by ring
        _ ≤ s + K * logSize v * Real.exp (-(c * ‖v‖)) *
            (κ * ‖v‖ * Real.exp (c / 2 * ‖v‖)) :=
            add_le_add le_rfl (mul_le_mul h1 (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hκc (norm_nonneg v))) hκv)
              (mul_nonneg hκv (Real.exp_pos _).le) (hs.trans h1))
        _ = s + κ * (K * (logSize v * ‖v‖) *
            (Real.exp (-(c * ‖v‖)) * Real.exp (c / 2 * ‖v‖))) := by ring
        _ ≤ _ := by
            rw [← Real.exp_add]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul
              (mul_le_mul_of_nonneg_left (logSize_mul_norm_le v) hK.le)
              (Real.exp_le_exp.2 (le_of_eq (by ring))) (Real.exp_pos _).le
              (mul_nonneg hK.le (add_nonneg (norm_nonneg v) zero_le_one))) hκ0.le)
    refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
    rw [lintegral_add_left (measurable_right hβm x), lintegral_bornDensity hB,
      lintegral_sub_left (fun v => ENNReal.ofReal (κ * (K * (‖v‖ + 1) *
        Real.exp (-(c / 2 * ‖v‖))))) x,
      ← ofReal_integral_eq_lintegral_ofReal (hK₂i.const_mul κ)
        (.of_forall fun v => mul_nonneg hκ0.le (mul_nonneg (mul_nonneg hK.le
          (add_nonneg (norm_nonneg v) zero_le_one)) (Real.exp_pos _).le)),
      integral_const_mul, e1, inv_one,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg hκ0.le hK₂0)]
  set ρ := ENNReal.ofReal (1 - θ₀ / 2) with hρ
  have hθ1 : θ₀ ≤ 1 := by linarith only [hm0, hm1]
  have hρm : ENNReal.ofReal (16 * η ^ 2) * ENNReal.ofReal (1 + κ * K₂) ≤ ρ := by
    rw [← ENNReal.ofReal_mul hm0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : 0 ≤ κ * K₂ := mul_nonneg hκ0.le hK₂0
    have h1 : 16 * η ^ 2 ≤ 1 := by linarith only [hm1, hθ₀]
    linarith only [mul_le_of_le_one_left h0 h1, hm1, hκK]
  have hterm : ∀ (k : ℕ) (x y : Plane), observedTerm η b θ (16 * η ^ 2) univ (k + 1) x y *
      expWeight κ (x - y) ≤ 2 * M * ρ ^ k := by
    have hrec : ∀ (k : ℕ) (x y : Plane), observedTerm η b θ (16 * η ^ 2) univ (k + 1) x y *
        expWeight κ (x - y) ≤ ENNReal.ofReal (16 * η ^ 2) * ∫⁻ z,
          (bornDensity η b (θ + 16 * η ^ 2) x z * expWeight κ (x - z)) *
          (observedTerm η b θ (16 * η ^ 2) univ k z y * expWeight κ (z - y)) := by
      intro k x y
      rw [observedTerm_succ' hB, mul_assoc, ← lintegral_mul_const' _ _ (expWeight_ne_top _ _)]
      refine mul_le_mul_right (lintegral_mono fun z => ?_) _
      rw [mul_mul_mul_comm]
      refine mul_le_mul_right ?_ _
      exact expWeight_le hκ0.le x z y
    intro k
    induction k with
    | zero =>
      intro x y
      refine (hrec 0 x y).trans ?_
      have h1 : ENNReal.ofReal (16 * η ^ 2) ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith only [hm1, hθ₀])
      rw [pow_zero, mul_one]
      refine (mul_le_of_le_one_left' h1).trans ?_
      have hne : ∀ᵐ z, z ≠ x ∧ z ≠ y := (ae_ne_point x).and (ae_ne_point y)
      calc _ ≤ ∫⁻ z, (P (x - z) ^ (2 : ℝ) + P (z - y) ^ (2 : ℝ)) := by
            refine lintegral_mono_ae (hne.mono fun z hz => ?_)
            refine (mul_le_mul' (hβ x z hz.1.symm) (hβ z y hz.2)).trans ?_
            simp only [ENNReal.rpow_two]
            rcases le_total (P (x - z)) (P (z - y)) with h | h
            · refine le_trans ?_ le_add_self
              rw [sq]; exact mul_le_mul_left h _
            · refine le_trans ?_ le_self_add
              rw [sq]; exact mul_le_mul_right h _
        _ = 2 * M := by
            have h4 : Measurable fun z => P (x - z) ^ (2 : ℝ) :=
              (hPm.comp (measurable_const.sub measurable_id)).pow_const _
            rw [lintegral_add_left h4, lintegral_sub_left (fun v => P v ^ (2 : ℝ)),
              lintegral_sub_right (fun v => P v ^ (2 : ℝ)), two_mul]
    | succ k ih =>
      intro x y
      refine (hrec (k + 1) x y).trans ?_
      calc _ ≤ ENNReal.ofReal (16 * η ^ 2) * ∫⁻ z,
            (bornDensity η b (θ + 16 * η ^ 2) x z * expWeight κ (x - z)) * (2 * M * ρ ^ k) :=
            mul_le_mul_right (lintegral_mono fun z => mul_le_mul_right (ih z y) _) _
        _ = ENNReal.ofReal (16 * η ^ 2) * (∫⁻ z,
            bornDensity η b (θ + 16 * η ^ 2) x z * expWeight κ (x - z)) * (2 * M * ρ ^ k) := by
            have h5 : Measurable fun z =>
                bornDensity η b (θ + 16 * η ^ 2) x z * expWeight κ (x - z) :=
              (measurable_right hβm x).mul (hWm.comp (measurable_const.sub measurable_id))
            rw [lintegral_mul_const _ h5]
            exact (mul_assoc _ _ _).symm
        _ ≤ ENNReal.ofReal (16 * η ^ 2) * ENNReal.ofReal (1 + κ * K₂) * (2 * M * ρ ^ k) :=
            mul_le_mul_left (mul_le_mul_right (hmass x) _) _
        _ ≤ ρ * (2 * M * ρ ^ k) := mul_le_mul_left hρm _
        _ = _ := by rw [pow_succ]; ring
  have hgeo : ∑' k : ℕ, ρ ^ k = ENNReal.ofReal (2 / θ₀) := by
    rw [ENNReal.tsum_geometric, hρ, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by linarith only [hθ1, hθ₀]),
      ← ENNReal.ofReal_inv_of_pos (by linarith only [hθ₀]), sub_sub_cancel, inv_div]
  have h0 := one_le_logSize (x - y)
  have hL : 0 ≤ logSize (x - y) := zero_le_one.trans h0
  have hM0 : 0 ≤ 2 * M.toReal * (2 / θ₀) := mul_nonneg
    (mul_nonneg zero_le_two ENNReal.toReal_nonneg) (div_nonneg zero_le_two hθ₀.le)
  have hsum : greenDensity η b θ x y * expWeight κ (x - y) ≤
      ENNReal.ofReal ((K + 2 * M.toReal * (2 / θ₀)) * logSize (x - y)) := by
    rw [greenDensity, observedDensity, tsum_eq_zero_add' ENNReal.summable, add_mul,
      ← ENNReal.tsum_mul_right]
    calc _ ≤ P (x - y) + ∑' k, 2 * M * ρ ^ k :=
          add_le_add (hβ x y hxy) (ENNReal.tsum_le_tsum fun k => hterm k x y)
      _ = P (x - y) + ENNReal.ofReal (2 * M.toReal * (2 / θ₀)) := by
          rw [ENNReal.tsum_mul_left, hgeo, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hMt]
          norm_num
      _ ≤ ENNReal.ofReal (K * logSize (x - y)) +
          ENNReal.ofReal (2 * M.toReal * (2 / θ₀) * logSize (x - y)) := by
          refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
          · exact mul_le_of_le_one_right (mul_nonneg hK.le hL) (Real.exp_le_one_iff.2
              (neg_nonpos.2 (mul_nonneg (div_nonneg hc.le zero_le_two) (norm_nonneg _))))
          · exact le_mul_of_one_le_right hM0 h0
      _ = _ := by
          rw [← ENNReal.ofReal_add (mul_nonneg hK.le hL) (mul_nonneg hM0 hL), ← add_mul]
  calc greenDensity η b θ x y = greenDensity η b θ x y * expWeight κ (x - y) *
        ENNReal.ofReal (Real.exp (-(κ * ‖x - y‖))) := by
        rw [mul_assoc, expWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg (add_nonneg hK.le hM0) hL)]
        exact mul_le_mul_left hsum _

end PlanarDrift.Res
