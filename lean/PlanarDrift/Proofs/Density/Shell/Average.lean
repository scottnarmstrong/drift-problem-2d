module

public import PlanarDrift.Proofs.Density.Shell.Lengths
public import PlanarDrift.Proofs.Model.SetupMaps

/-! Averages `∫ ν(a) G(b, a) da` of random functions: measurability, the second moment and the mean
(§9.3), and the weight `ν = ν_r - ν_{r'}` of the proof of p.SC.shell. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift

namespace DensShell

/-- The inequality of Cauchy and Schwarz for a weight. -/
lemma lintegral_weight_sq_le {α : Type*} [MeasurableSpace α] {ρ : Measure α} {u v : α → ℝ≥0∞}
    (hu : AEMeasurable u ρ) (hv : AEMeasurable v ρ) :
    (∫⁻ a, u a * v a ∂ρ) ^ 2 ≤ (∫⁻ a, u a ∂ρ) * ∫⁻ a, u a * v a ^ 2 ∂ρ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ Real.HolderConjugate.two_two
    (hu.pow_const (1 / 2 : ℝ)) ((hu.pow_const (1 / 2 : ℝ)).mul hv)
  have e : ∀ x : ℝ≥0∞, x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have e2 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, ← mul_assoc, e, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, e2] at h
  calc _ ≤ ((∫⁻ a, u a ∂ρ) ^ (1 / 2 : ℝ) * (∫⁻ a, u a * v a ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast]
        simp only [Nat.cast_ofNat, e2, ENNReal.rpow_ofNat]

lemma measurable_slice {G : Drift → Plane → ℝ} (hG : Measurable fun q : Drift × Plane => G q.1 q.2)
    (a : Plane) : Measurable fun b => G b a :=
  hG.comp (measurable_id.prodMk measurable_const)

/-- The second moment and the mean of an average over `a`. -/
lemma average_moments {μ : Measure Drift} [IsProbabilityMeasure μ] {ν : Plane → ℝ}
    {G : Drift → Plane → ℝ} {N K : ℝ} (hν : Integrable ν) (hνm : Measurable ν)
    (hN : ∫ a, |ν a| ≤ N) (hG : Measurable fun q : Drift × Plane => G q.1 q.2)
    (hK0 : 0 ≤ K)
    (hK : ∀ a, ∫⁻ b, ENNReal.ofReal (G b a ^ 2) ∂μ ≤ ENNReal.ofReal K) :
    (Measurable fun b => ∫ a, ν a * G b a) ∧
      ∫⁻ b, ENNReal.ofReal ((∫ a, ν a * G b a) ^ 2) ∂μ ≤ ENNReal.ofReal (N ^ 2 * K) ∧
      (Measurable fun a => ∫ b, G b a ∂μ) ∧ (∀ a, |∫ b, G b a ∂μ| ≤ √K) ∧
      ∫ b, (∫ a, ν a * G b a) ∂μ = ∫ a, ν a * ∫ b, G b a ∂μ := by
  replace hG : Measurable (Function.uncurry G) := hG
  have hN0 : 0 ≤ N := (integral_nonneg fun _ => abs_nonneg _).trans hN
  have hNe : ∫⁻ a, ‖ν a‖ₑ ≤ ENNReal.ofReal N := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hν]
    exact ENNReal.ofReal_le_ofReal hN
  have hF : Measurable (Function.uncurry fun (b : Drift) (a : Plane) => ν a * G b a) :=
    (hνm.comp measurable_snd).mul hG
  have hsq : ∀ x : ℝ, ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ 2 := fun x => by
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
  have hGb : ∀ a, Measurable fun b => G b a := fun a =>
    hG.comp (measurable_id.prodMk measurable_const)
  have hGa : ∀ b, Measurable fun a => G b a := fun b =>
    hG.comp (measurable_const.prodMk measurable_id)
  have hm : ∀ a, (∫⁻ b, ‖G b a‖ₑ ∂μ) ^ 2 ≤ ENNReal.ofReal K := fun a => by
    have h := lintegral_weight_sq_le (ρ := μ) (u := fun _ => 1) aemeasurable_const
      (hGb a).enorm.aemeasurable
    simp only [one_mul, lintegral_const, measure_univ, ← hsq] at h
    exact h.trans (hK a)
  have hm' : ∀ a, ∫⁻ b, ‖G b a‖ₑ ∂μ ≤ ENNReal.ofReal √K := fun a => by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ((hm a).trans ?_)
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hK0]
  refine ⟨(StronglyMeasurable.integral_prod_right hF.stronglyMeasurable).measurable, ?_,
    (StronglyMeasurable.integral_prod_left hG.stronglyMeasurable).measurable, fun a => ?_, ?_⟩
  · have h1 : ∀ b, ENNReal.ofReal ((∫ a, ν a * G b a) ^ 2) ≤
        ENNReal.ofReal N * ∫⁻ a, ‖ν a‖ₑ * ‖G b a‖ₑ ^ 2 := fun b => by
      rw [hsq]
      calc _ ≤ (∫⁻ a, ‖ν a‖ₑ * ‖G b a‖ₑ) ^ 2 := by
            gcongr
            refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
            simp only [enorm_mul]
        _ ≤ _ := (lintegral_weight_sq_le hνm.enorm.aemeasurable (hGa b).enorm.aemeasurable).trans
            (by gcongr)
    calc _ ≤ ∫⁻ b, (ENNReal.ofReal N * ∫⁻ a, ‖ν a‖ₑ * ‖G b a‖ₑ ^ 2) ∂μ := lintegral_mono h1
      _ = ENNReal.ofReal N * ∫⁻ a, ‖ν a‖ₑ * ∫⁻ b, ‖G b a‖ₑ ^ 2 ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap]
          · congr 1
            refine lintegral_congr fun a => ?_
            rw [lintegral_const_mul _ ((hGb a).enorm.pow_const 2)]
          · exact ((hνm.comp measurable_snd).enorm.mul (hG.enorm.pow_const 2)).aemeasurable
      _ ≤ ENNReal.ofReal N * ∫⁻ a, ‖ν a‖ₑ * ENNReal.ofReal K := by
          gcongr with a
          simpa only [hsq] using hK a
      _ ≤ ENNReal.ofReal N * (ENNReal.ofReal N * ENNReal.ofReal K) := by
          rw [lintegral_mul_const _ hνm.enorm]
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul hN0, ← ENNReal.ofReal_mul hN0]
          congr 1
          ring
  · have h := (enorm_integral_le_lintegral_enorm fun b => G b a).trans (hm' a)
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)] at h
  · rw [integral_integral_swap]
    · simp only [integral_const_mul]
    · refine ⟨hF.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hF.enorm.aemeasurable]
      calc _ = ∫⁻ a, ‖ν a‖ₑ * ∫⁻ b, ‖G b a‖ₑ ∂μ := by
            refine lintegral_congr fun a => ?_
            simp only [Function.uncurry_apply_pair, enorm_mul]
            rw [lintegral_const_mul _ (hGb a).enorm]
        _ ≤ ∫⁻ a, ‖ν a‖ₑ * ENNReal.ofReal √K := by gcongr with a; exact hm' a
        _ < ∞ := by
            rw [lintegral_mul_const _ hνm.enorm]
            exact ENNReal.mul_lt_top (hNe.trans_lt ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top

section

variable {η Q : ℝ} (H : Comparable η Q)
include H

/-- `r_j` and `r_{j+1}` are multiples of `16 h`. -/
lemma Comparable.multiples (j : ℕ) :
    (∃ n : ℕ, 1 ≤ n ∧ shellRadius η Q j = 16 * n * shellTile η Q j) ∧
      ∃ n : ℕ, 1 ≤ n ∧ shellRadius η Q (j + 1) = 16 * n * shellTile η Q j := by
  obtain ⟨⟨i, hi, h1⟩, -⟩ := H.tile j
  obtain ⟨p, hp⟩ := shellRadius_eq_pow η Q j
  obtain ⟨p', hp'⟩ := shellRadius_eq_pow η Q (j + 1)
  have h2 : p ≤ p' := by
    have h := H.radius_mono (Nat.le_succ j)
    rw [Nat.succ_eq_add_one, hp, hp'] at h
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
  have h3 : (2 : ℝ) ^ i = 16 * 2 ^ (i - 4) := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
    congr 1; omega
  refine ⟨⟨2 ^ (i - 4), Nat.one_le_two_pow, ?_⟩, ⟨2 ^ (p' - p) * 2 ^ (i - 4),
    Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩⟩
  · push_cast
    rw [← h3]; exact h1
  · have h4 : shellRadius η Q (j + 1) = 2 ^ (p' - p) * shellRadius η Q j := by
      rw [hp, hp', ← pow_add]; congr 1; omega
    rw [h4, h1, h3]
    push_cast
    ring

lemma Comparable.tile_pos (j : ℕ) : 0 < shellTile η Q j := by
  have hg := H.coupling_pos j
  have hr := one_le_shellRadius η Q j
  exact lt_trans (by positivity) (H.tile j).2.1

/-- The weight `ν`. -/
lemma Comparable.weight (hW : Density.ShellWeight.Stmt) (j : ℕ) :
    Continuous (shellWeight η Q j) ∧ Integrable (shellWeight η Q j) ∧
      ∫ a, |shellWeight η Q j a| ≤ 2 ∧
      ∀ a, shellWeight η Q j a ≠ 0 → 9 / 20 * shellRadius η Q j < ‖a‖ ∧
        ‖a‖ < 21 / 20 * shellRadius η Q (j + 1) := by
  obtain ⟨C, hW⟩ := hW
  obtain ⟨⟨n, hn, e⟩, n', hn', e'⟩ := H.multiples j
  obtain ⟨a1, a2, a3, -, a5, -⟩ := hW _ _ n (H.tile_pos j) hn e
  obtain ⟨b1, b2, b3, -, b5, -⟩ := hW _ _ n' (H.tile_pos j) hn' e'
  have ia : Integrable (ringAverage (shellRadius η Q j) (shellTile η Q j)) := by
    by_contra h; rw [integral_undef h] at a3; norm_num at a3
  have ib : Integrable (ringAverage (shellRadius η Q (j + 1)) (shellTile η Q j)) := by
    by_contra h; rw [integral_undef h] at b3; norm_num at b3
  have hm := H.radius_mono (Nat.le_succ j)
  have hr := one_le_shellRadius η Q j
  refine ⟨a1.sub b1, ia.sub ib, ?_, fun a ha => ?_⟩
  · calc _ ≤ ∫ a, (ringAverage (shellRadius η Q j) (shellTile η Q j) a +
          ringAverage (shellRadius η Q (j + 1)) (shellTile η Q j) a) := by
          refine integral_mono (ia.sub ib).abs (ia.add ib) fun a => ?_
          exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (a2 a), abs_of_nonneg (b2 a)])
      _ = _ := by rw [integral_add ia ib, a3, b3]; norm_num
  · by_cases h : ringAverage (shellRadius η Q j) (shellTile η Q j) a = 0
    · have h' : ringAverage (shellRadius η Q (j + 1)) (shellTile η Q j) a ≠ 0 := fun h' =>
        ha (by rw [shellWeight, h, h', sub_zero])
      have := b5 a h'
      exact ⟨by linarith [this.1], this.2⟩
    · have := a5 a h
      exact ⟨this.1, by linarith [this.2]⟩

end

end DensShell

end PlanarDrift
