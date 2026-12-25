module

public import PlanarDrift.Proofs.Elliptic.SmallA.Diffusivity
public import PlanarDrift.Proofs.Elliptic.SmallA.ExcessBound
public import PlanarDrift.Proofs.Elliptic.SmallA.Series
public import PlanarDrift.Proofs.Residual.Params.DBound
public import PlanarDrift.Proofs.Residual.Params.SmallestGood
public import PlanarDrift.Proofs.Residual.Tests.TestsDensity
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Residual2

/-! `Residual.Smallest`, Step 4 of Lemma 11.10, §11.5: the scales `t ≤ K τ_*`. For `r ≥
g^{-P/4}` the crude bound suffices; for `r < g^{-P/4}` every square of side `τ_* r ∈ [1,2)` has the
drift itself as a completion, and the density at the length `r` is bounded by l.CU.comparison. -/

public section

open Filter Topology Set Real MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace ResParams

/-- `|∫ 𝐟·φ|` for a test function at scale `t`, if the density is at most `B` on its ball. -/
lemma abs_rhs_le {S : Scales} {b : Drift} {t B : ℝ} {x : Plane} {φ : Plane → Plane}
    (hφ : IsTestAt t x φ) (ht : 0 < t) (hr : 0 ≤ S.r) (hη : 0 ≤ S.η) (hB : 0 ≤ B)
    (hρ : ∀ y ∈ Metric.ball x t, |density S.η b S.r (S.r • y)| ≤ B) :
    |S.rhs b φ| ≤ π * t ^ 2 * (B * (S.r * S.η + |S.σ - 1| * (2 / t))) := by
  set C : ℝ := B * (S.r * S.η + |S.σ - 1| * (2 / t)) with hC
  have hC0 : 0 ≤ C := mul_nonneg hB (add_nonneg (mul_nonneg hr hη)
    (mul_nonneg (abs_nonneg _) (by positivity)))
  have e : S.rhs b φ = ∫ y, (⟪rescale 0 S.r
      (fun y => (S.r * S.η * density S.η b S.r y) • b y) y, φ y⟫ +
      rescale 0 S.r (fun y => (S.σ - 1) * density S.η b S.r y) y * divergence φ y) := rfl
  have hball : volume.real (Metric.ball x t) = π * t ^ 2 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal pi_pos.le, mul_comm]
  have hfin : volume (Metric.ball x t) ≠ ∞ := measure_ball_lt_top.ne
  have hgi : Integrable ((Metric.ball x t).indicator fun _ => C) := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const hfin
  have hbound : ∫ y, (Metric.ball x t).indicator (fun _ => C) y = π * t ^ 2 * C := by
    rw [integral_indicator_const C measurableSet_ball, hball, smul_eq_mul]
  rw [e, ← Real.norm_eq_abs, ← hbound]
  refine norm_integral_le_of_norm_le hgi (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Metric.ball x t
  swap
  · have h0 : y ∉ tsupport φ := fun h => hy (hφ.support h)
    have h1 : φ y = 0 := image_eq_zero_of_notMem_tsupport h0
    have h2 : divergence φ y = 0 := by
      simp [divergence, fderiv_of_notMem_tsupport ℝ h0]
    simp [h1, h2, hy]
  rw [indicator_of_mem hy]
  have hd : ‖fderiv ℝ φ y‖ ≤ t⁻¹ := by
    have h1 := hφ.bound 1 (by norm_num) y
    rw [pow_one, norm_iteratedFDeriv_one] at h1
    rwa [← one_div, le_div_iff₀' ht]
  have hdiv : |divergence φ y| ≤ 2 / t := by
    have h1 : ∀ i : Fin 2, |(fderiv ℝ φ y (EuclideanSpace.single i 1)) i| ≤ t⁻¹ := fun i => by
      have h2 := PiLp.norm_apply_le (fderiv ℝ φ y (EuclideanSpace.single i 1)) i
      rw [Real.norm_eq_abs] at h2
      refine h2.trans (((fderiv ℝ φ y).le_opNorm _).trans ?_)
      rw [PiLp.norm_single, norm_one, mul_one]
      exact hd
    unfold divergence
    refine (abs_add_le _ _).trans ((add_le_add (h1 0) (h1 1)).trans_eq ?_)
    ring
  have hφ1 : ‖φ y‖ ≤ 1 := by
    have h1 := hφ.bound 0 (by norm_num) y
    rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
  have hρy : |density S.η b S.r (0 + S.r • y)| ≤ B := by rw [zero_add]; exact hρ y hy
  have h1 : ‖⟪rescale 0 S.r (fun y => (S.r * S.η * density S.η b S.r y) • b y) y, φ y⟫‖ ≤
      S.r * S.η * B := by
    refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
    have h2 : ‖rescale 0 S.r (fun y => (S.r * S.η * density S.η b S.r y) • b y) y‖ ≤
        S.r * S.η * B := by
      rw [rescale, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hr hη)]
      refine (mul_le_of_le_one_right ?_ (Drift.norm_value_le b _)).trans
        (mul_le_mul_of_nonneg_left hρy (mul_nonneg hr hη))
      exact mul_nonneg (mul_nonneg hr hη) (abs_nonneg _)
    exact (mul_le_mul h2 hφ1 (norm_nonneg _)
      (mul_nonneg (mul_nonneg hr hη) hB)).trans_eq (mul_one _)
  have h3 : ‖rescale 0 S.r (fun y => (S.σ - 1) * density S.η b S.r y) y * divergence φ y‖ ≤
      |S.σ - 1| * B * (2 / t) := by
    rw [Real.norm_eq_abs, rescale, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hρy (abs_nonneg _)) hdiv (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) hB)
  refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans_eq ?_)
  rw [hC]; ring

/-- `μ(τ)/τ ≤ K μ(t)/t` for `t ≤ K τ`. -/
lemma weight_quot_le {S : Scales} (hg : 0 < S.g) {t τ K : ℝ} (ht : 0 < t) (hτ : 0 < τ)
    (hK : 1 ≤ K) (h : t ≤ K * τ) : S.weight τ / τ ≤ K * (S.weight t / t) := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have h1 := weight_div_le (S := S) hg ht h
  have h2 : τ ≤ K * τ := le_mul_of_one_le_left hτ.le hK
  have hmono : S.weight τ ≤ S.weight (K * τ) := by
    unfold Scales.weight
    have h3 : 0 ≤ max τ (S.g ^ (S.P / 8)) := le_max_of_le_left hτ.le
    exact mul_le_mul (rpow_le_rpow hτ.le h2 (by norm_num))
      (rpow_le_rpow h3 (max_le_max h2 le_rfl) (by norm_num)) (rpow_nonneg h3 _)
      (rpow_nonneg (by positivity) _)
  have h4 : S.weight τ / τ ≤ K * (S.weight (K * τ) / (K * τ)) := by
    have e : K * (S.weight (K * τ) / (K * τ)) = S.weight (K * τ) / τ := by
      rw [mul_div_assoc', mul_div_mul_left _ _ hK0.ne']
    rw [e]
    exact div_le_div_of_nonneg_right hmono hτ.le
  exact h4.trans (mul_le_mul_of_nonneg_left h1 hK0.le)

/-- The first case of Step 4, `r ≥ g^{-P/4}`: the crude bound and (11.13). -/
lemma crude_small {g P t K C E X : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hP : 400 ≤ P) (ht : 0 < t)
    (hK : 1 ≤ K) (htK : t ≤ K * (2 * g ^ (P / 4))) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hX : t ^ (49 / 50 : ℝ) * g ^ (P / 400) ≤ X) :
    C * g ^ (-(P / 1000)) * t ^ (1 - 1 / 1000 : ℝ) * E ≤ 2 * C * K * √g * X * E := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have h2K : 0 ≤ 2 * K := mul_nonneg zero_le_two hK0
  have h1 : t ^ (1 - 1 / 1000 : ℝ) = t ^ (49 / 50 : ℝ) * t ^ (19 / 1000 : ℝ) := by
    rw [← rpow_add ht]; congr 1; norm_num
  have h2 : t ^ (19 / 1000 : ℝ) ≤ 2 * K * g ^ (19 * P / 4000) := by
    refine (rpow_le_rpow ht.le htK (by norm_num)).trans ?_
    have h3 : K * (2 * g ^ (P / 4)) = (2 * K) * g ^ (P / 4) := by ring
    rw [h3, mul_rpow h2K (rpow_nonneg hg.le _), ← rpow_mul hg.le]
    refine mul_le_mul ?_ (le_of_eq (by congr 1; ring)) (rpow_nonneg hg.le _) h2K
    exact (rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le one_le_two hK)
      (by norm_num : (19 / 1000 : ℝ) ≤ 1)).trans_eq (rpow_one _)
  have h4 : g ^ (-(P / 1000)) * g ^ (19 * P / 4000) ≤ √g * g ^ (P / 400) := by
    rw [sqrt_eq_rpow, ← rpow_add hg, ← rpow_add hg]
    exact rpow_le_rpow_of_exponent_ge hg hg1 (by linear_combination (1 / 800 : ℝ) * hP)
  have h5 : 0 ≤ t ^ (49 / 50 : ℝ) := rpow_nonneg ht.le _
  have h6 := rpow_nonneg hg.le (-(P / 1000))
  have h7 : g ^ (-(P / 1000)) * t ^ (19 / 1000 : ℝ) ≤ 2 * K * (√g * g ^ (P / 400)) := by
    refine (mul_le_mul_of_nonneg_left h2 h6).trans ?_
    have e : g ^ (-(P / 1000)) * (2 * K * g ^ (19 * P / 4000)) =
        2 * K * (g ^ (-(P / 1000)) * g ^ (19 * P / 4000)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h4 h2K
  have h8 : 0 ≤ 2 * K * √g := mul_nonneg h2K (sqrt_nonneg _)
  calc C * g ^ (-(P / 1000)) * t ^ (1 - 1 / 1000 : ℝ) * E
      = C * (t ^ (49 / 50 : ℝ) * (g ^ (-(P / 1000)) * t ^ (19 / 1000 : ℝ))) * E := by
        rw [h1]; ring
    _ ≤ C * (t ^ (49 / 50 : ℝ) * (2 * K * (√g * g ^ (P / 400)))) * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h7 h5) hC) hE
    _ = C * (2 * K * √g) * (t ^ (49 / 50 : ℝ) * g ^ (P / 400)) * E := by ring
    _ ≤ C * (2 * K * √g) * X * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (mul_nonneg hC h8)) hE
    _ = _ := by ring

/-- The second case of Step 4: the arithmetic. -/
lemma small_arith {a w t r η σ1 g K E lam Cc cη Cp : ℝ} (ht : 0 < t) (hw : 0 ≤ w) (ha : 0 ≤ a)
    (hE : 0 ≤ E) (hη : 0 ≤ η) (hlam : 0 ≤ lam) (hK : 1 ≤ K)
    (hCc : 0 ≤ Cc) (hrt : r * t ≤ 2 * K) (hηg : η ≤ cη * √g) (hσg : σ1 ≤ 2 * Cp * √g) :
    π * t ^ 2 * (2 * Cc * (1 + 2 * lam * K) * (1 + a) * E * (w / t) * (r * η + σ1 * (2 / t))) ≤
      π * (2 * Cc * (1 + 2 * lam * K)) * (2 * K * cη + 4 * Cp) * √g * (1 + a) * w * E := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have h2K : 0 ≤ 2 * K := mul_nonneg zero_le_two hK0
  have h1 : t ^ 2 * ((w / t) * (r * η + σ1 * (2 / t))) = w * ((r * t) * η + 2 * σ1) := by
    field_simp
  have h2 : (r * t) * η + 2 * σ1 ≤ (2 * K * cη + 4 * Cp) * √g := by
    have h3 : (r * t) * η ≤ 2 * K * (cη * √g) :=
      mul_le_mul hrt hηg hη h2K
    exact (add_le_add h3 (mul_le_mul_of_nonneg_left hσg zero_le_two)).trans_eq (by ring)
  set R : ℝ := 2 * Cc * (1 + 2 * lam * K) with hR
  have hR0 : 0 ≤ R := by
    exact mul_nonneg (mul_nonneg zero_le_two hCc)
      (add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two hlam) hK0))
  have h4 : 0 ≤ π * R * (1 + a) * E * w :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg pi_pos.le hR0)
      (add_nonneg zero_le_one ha)) hE) hw
  calc π * t ^ 2 * (R * (1 + a) * E * (w / t) * (r * η + σ1 * (2 / t)))
      = π * R * (1 + a) * E * (t ^ 2 * ((w / t) * (r * η + σ1 * (2 / t)))) := by ring
    _ = π * R * (1 + a) * E * w * ((r * t) * η + 2 * σ1) := by rw [h1]; ring
    _ ≤ π * R * (1 + a) * E * w * ((2 * K * cη + 4 * Cp) * √g) :=
        mul_le_mul_of_nonneg_left h2 h4
    _ = _ := by ring

/-- For `r < g^{-P/4}`: `g₀ ≤ 2g`, so `η` and `|σ - 1|` are at most `C g^{1/2}`, §11.5. -/
lemma strength_small {S : Scales} {Cp : ℝ} (hQ : 0 < S.Q) (hη : 0 < S.η) (hr1 : 1 ≤ S.r)
    (hCp : 0 < Cp) (hg : 0 < S.g) (hg1 : S.g ≤ 1) (hP : 1 ≤ S.P) (hl : 0 ≤ log S.g⁻¹)
    (hPg : S.P * log S.g⁻¹ * S.g ≤ 1) (hsmall : S.r < S.g ^ (-(S.P / 4)))
    (hσ : |S.σ - 1| ≤ Cp * coupling S.η S.Q 1 ^ (3 / 5 : ℝ)) :
    S.η ≤ √(8 * π / S.Q) * √S.g ∧ |S.σ - 1| ≤ 2 * Cp * √S.g := by
  set l := log S.g⁻¹ with hldef
  have hr0 : 0 < S.r := lt_of_lt_of_le one_pos hr1
  have hg0 : coupling S.η S.Q 1 = S.η ^ 2 * S.Q / (4 * π) := by
    unfold coupling
    rw [max_self, idealCoupling, Real.log_one, add_zero, inv_inv]
  have hg00 : 0 < coupling S.η S.Q 1 := by rw [hg0]; positivity
  have hg02 : coupling S.η S.Q 1 ≤ 2 * S.g := by
    have h1 : S.g⁻¹ = (coupling S.η S.Q 1)⁻¹ + log S.r := by
      rw [hg0]; exact coupling_inv hr1
    have h3 : log S.r ≤ S.P / 4 * l := by
      have h4 := log_le_log hr0 hsmall.le
      rw [log_rpow hg] at h4
      rw [hldef, log_inv]; exact h4.trans_eq (by ring)
    have h5 : S.P / 4 * l ≤ S.g⁻¹ / 2 := by
      have h7 : S.P * l ≤ S.g⁻¹ := by
        rw [← one_div, le_div_iff₀ hg]; exact hPg
      have : 0 ≤ S.P * l := mul_nonneg (zero_le_one.trans hP) hl
      linear_combination (1 / 2 : ℝ) * h7 + (1 / 4 : ℝ) * this
    have h8 : S.g⁻¹ / 2 ≤ (coupling S.η S.Q 1)⁻¹ := by linear_combination h1 + h3 + h5
    have h10 := inv_anti₀ (div_pos (inv_pos.2 hg) two_pos) h8
    rwa [inv_inv, inv_div, div_inv_eq_mul] at h10
  constructor
  · rw [← sqrt_mul (div_nonneg (by positivity) hQ.le)]
    refine le_sqrt_of_sq_le ?_
    have h1 := hg02
    rw [hg0, div_le_iff₀ (by positivity)] at h1
    have e : 8 * π / S.Q * S.g = 2 * S.g * (4 * π) / S.Q := by ring
    rw [e, le_div_iff₀ hQ]
    exact h1
  · refine hσ.trans ?_
    have h3 : coupling S.η S.Q 1 ^ (3 / 5 : ℝ) ≤ 2 * √S.g := by
      refine (rpow_le_rpow hg00.le hg02 (by norm_num)).trans ?_
      rw [mul_rpow (by norm_num) hg.le, sqrt_eq_rpow]
      exact mul_le_mul ((rpow_le_rpow_of_exponent_le one_le_two
        (by norm_num : (3 / 5 : ℝ) ≤ 1)).trans_eq (rpow_one 2))
        (rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)) (rpow_nonneg hg.le _) (by norm_num)
    exact (mul_le_mul_of_nonneg_left h3 hCp.le).trans_eq (by ring)

/-- For `η` small the drift is a completion of every square of side `s ∈ [1,2]`, §11.5. -/
lemma completion_small {S : Scales} {b : Drift} {s Cs cs Ca ca : ℝ}
    (hμ : IsDriftLaw S.μ S.Q)
    (hser : ∀ (η r : ℝ) (b : Plane → Plane), 0 < η → 0 < r → η * r ≤ cs →
      Measurable b → (∀ x, ‖b x‖ ≤ 1) →
      (∀ x, |density η b r x - 1| ≤ Cs * (η * r) ∧ |stream η b r x| ≤ Cs * (η * r) ∧
        ‖r • residual η b r x‖ ≤ Cs * (η * r) ∧
        ‖r ^ 2 • fderiv ℝ (residual η b r) x‖ ≤ Cs * (η * r)) ∧
      ∀ z : Plane, holderNorm (99 / 100) z r (fun x => r • residual η b r x) ≤
        ENNReal.ofReal (Cs * (η * r)))
    (hdif : ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η r : ℝ),
      IsDriftLaw μ Q → 0 < η → 0 < r → η * r ≤ ca →
      |runningDiffusivity μ η r - 1| ≤ Ca * (η * r) ^ 2)
    (hCs : 0 < Cs) (hCa : 0 < Ca) (hη : 0 < S.η) (hη1 : S.η ≤ 1)
    (hηcs : 2 * S.η ≤ cs) (hηca : 2 * S.η ≤ ca) (hηM : 4 * (Cs + Ca) * S.η ≤ 1 / 8)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hN : 1 ≤ S.N)
    (hδ : 12 * (4 * (Cs + Ca) * S.η) * (S.N : ℝ) ^ 2 ≤ S.δ)
    (hg : 0 < coupling S.η S.Q s) (hg4 : coupling S.η S.Q s ≤ 1 / 4) (hP : 1 ≤ S.P) :
    (∀ X : Plane, IsCompletion S.μ S.Q S.η S.P S.N S.δ s X b b) ∧
      ∀ y, |density S.η b s y - 1| ≤ 1 / 4 := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4 * (Cs + Ca) * S.η := ⟨_, rfl⟩
  rw [← hM] at hηM hδ
  have hM0 : 0 ≤ M := by
    rw [hM]; exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hCs.le hCa.le)) hη.le
  have hηs : S.η * s ≤ 2 * S.η := by
    rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hs2 hη.le
  have hCsη : Cs * (S.η * s) ≤ M := by
    have h1 := mul_le_mul_of_nonneg_left hηs hCs.le
    have h2 : 0 ≤ Ca * S.η := mul_nonneg hCa.le hη.le
    have h3 : 0 ≤ Cs * S.η := mul_nonneg hCs.le hη.le
    rw [hM]; linear_combination h1 + 4 * h2 + 2 * h3
  have hCaη : Ca * (S.η * s) ^ 2 ≤ M := by
    have h0 : 0 ≤ S.η * s := mul_nonneg hη.le hs0.le
    have h1 := pow_le_pow_left₀ h0 hηs 2
    have h3 : (2 * S.η) ^ 2 ≤ 4 * S.η := by
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη1 hη.le)
        (show (0 : ℝ) ≤ 4 by norm_num)
      rw [mul_one] at h
      exact (show (2 * S.η) ^ 2 = 4 * (S.η * S.η) by ring).le.trans h
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) hCa.le
    have h5 : 0 ≤ Cs * S.η := mul_nonneg hCs.le hη.le
    rw [hM]; linear_combination h4 + 4 * h5
  have hsig : |runningDiffusivity S.μ S.η s - 1| ≤ M :=
    (hdif S.μ S.Q S.η s hμ hη hs0 (hηs.trans hηca)).trans hCaη
  have hbm := Drift.measurable_coe b
  have hb1 := Drift.norm_value_le b
  obtain ⟨hser1, -⟩ := hser S.η s b hη hs0 (hηs.trans hηcs) hbm hb1
  obtain ⟨CD, -, hdens⟩ := Gauge.Density.proof (S.η * s)
  obtain ⟨CR, hres⟩ := Gauge.Residual.proof (S.η * s)
  have hcont := (hdens S.η s b hη.le hs0 le_rfl hbm hb1).1
  obtain ⟨hcd1, -, hkc, -, -⟩ := hres S.η s b hη.le hs0 le_rfl hbm hb1
  have hρs : ∀ y, |density S.η b s y - 1| ≤ M := fun y => (hser1 y).1.trans hCsη
  have hM4 : M ≤ 1 / 4 := hηM.trans (by norm_num)
  have hρs4 : ∀ y, |density S.η b s y - 1| ≤ 1 / 4 := fun y => (hρs y).trans hM4
  have hks : ∀ y, |stream S.η b s y| ≤ M := fun y => (hser1 y).2.1.trans hCsη
  have hes : ∀ y, ‖residual S.η b s y‖ ≤ M := fun y => by
    have h1 := ((hser1 y).2.2.1).trans hCsη
    rw [norm_smul, Real.norm_of_nonneg hs0.le] at h1
    exact (le_mul_of_one_le_left (norm_nonneg _) hs1).trans h1
  have hdes : ∀ y, ‖fderiv ℝ (residual S.η b s) y‖ ≤ M := fun y => by
    have h1 := ((hser1 y).2.2.2).trans hCsη
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg s)] at h1
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hs1)).trans h1
  refine ⟨fun X => ?_, hρs4⟩
  exact
    { agree := Eventually.of_forall fun _ => rfl
      good := goodHalo_of_bounds BC.ExcessBound.proof hs1 hs2 hN hcont hkc hρs4 hρs hks
        (fun y => (hks y).trans hM4) (hcd1.differentiable one_ne_zero) hM0 hes hdes
        hsig (hsig.trans hM4) hδ hg hg4 hP }

/-- The bound of `D` at the point `y ∈ B_t(x)`, §11.5. -/
lemma average_small {w wτ a g K lam ey E : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hlam : 0 ≤ lam) (hK : 1 ≤ K) (hw : 1 ≤ w) (hwτ : 0 ≤ wτ) (hquot : wτ ≤ K * w)
    (hey0 : 0 ≤ ey) (hey : ey ≤ 2 * E) (hE : 1 ≤ E) :
    0 ≤ lam * ey * (a * wτ + g) ∧
      1 + lam * ey * (a * wτ + g) ≤ (1 + 2 * lam * K) * ((1 + a) * E * w) := by
  have hsum : a * wτ + g ≤ K * (1 + a) * w := by
    have h6 := mul_le_mul_of_nonneg_left hquot ha
    have h7 : g ≤ K * w := hg1.trans (one_le_mul_of_one_le_of_one_le hK hw)
    exact (add_le_add h6 h7).trans_eq (by ring)
  have hsum0 : 0 ≤ a * wτ + g := add_nonneg (mul_nonneg ha hwτ) hg
  have h6 : lam * ey * (a * wτ + g) ≤ lam * (2 * E) * (K * (1 + a) * w) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hey hlam) hsum hsum0
      (mul_nonneg hlam (mul_nonneg zero_le_two (zero_le_one.trans hE)))
  have hY : 1 ≤ (1 + a) * E * w :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right ha) hE) hw
  refine ⟨mul_nonneg (mul_nonneg hlam hey0) hsum0, ?_⟩
  have e : lam * (2 * E) * (K * (1 + a) * w) = 2 * lam * K * ((1 + a) * E * w) := by ring
  rw [add_mul, one_mul]
  exact add_le_add hY (h6.trans_eq e)

/-- The last arithmetic of Step 4: the constants are absorbed into `Λ`. -/
lemma constant_small {Cc LD K K₀ cη Cp l L : ℝ} {kD : ℕ} (hCc : 0 ≤ Cc) (hLD : 0 ≤ LD)
    (hK : 0 ≤ K) (hK₀ : 0 ≤ K₀) (hcη : 0 ≤ cη) (hCp : 0 ≤ Cp) (hl : 1 ≤ l)
    (hKK : K ≤ K₀ * l ^ 4)
    (hL : π * (2 * Cc * (1 + 2 * LD * K₀)) * (2 * K₀ * cη + 4 * Cp) ≤ L) :
    π * (2 * Cc * (1 + 2 * (LD * l ^ kD) * K)) * (2 * K * cη + 4 * Cp) ≤ L * l ^ (kD + 8) := by
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  have hlam : 0 ≤ LD * l ^ kD := mul_nonneg hLD (pow_nonneg hl0 _)
  have hl41 : (1 : ℝ) ≤ l ^ 4 := one_le_pow₀ hl
  have h5 : 1 + 2 * (LD * l ^ kD) * K ≤ (1 + 2 * LD * K₀) * l ^ (kD + 4) := by
    have h6 : 2 * (LD * l ^ kD) * K ≤ 2 * LD * K₀ * l ^ (kD + 4) := by
      have h7 : 2 * (LD * l ^ kD) * K ≤ 2 * (LD * l ^ kD) * (K₀ * l ^ 4) :=
        mul_le_mul_of_nonneg_left hKK (mul_nonneg (by norm_num) hlam)
      exact h7.trans_eq (by rw [pow_add]; ring)
    have h8 : 1 ≤ l ^ (kD + 4) := one_le_pow₀ hl
    rw [add_mul, one_mul]
    exact add_le_add h8 h6
  have h9 : 2 * K * cη + 4 * Cp ≤ (2 * K₀ * cη + 4 * Cp) * l ^ 4 := by
    have h10 : 2 * K * cη ≤ 2 * (K₀ * l ^ 4) * cη :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by norm_num)) hcη
    have h11 : 4 * Cp ≤ 4 * Cp * l ^ 4 := le_mul_of_one_le_right (mul_nonneg (by norm_num) hCp) hl41
    exact (add_le_add h10 h11).trans_eq (by ring)
  have h13 : 0 ≤ 2 * K * cη + 4 * Cp :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two hK) hcη) (mul_nonneg (by norm_num) hCp)
  have h14 : 0 ≤ 1 + 2 * LD * K₀ :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two hLD) hK₀)
  have h15 : π * (2 * Cc * (1 + 2 * (LD * l ^ kD) * K)) * (2 * K * cη + 4 * Cp) ≤
      π * (2 * Cc * ((1 + 2 * LD * K₀) * l ^ (kD + 4))) * ((2 * K₀ * cη + 4 * Cp) * l ^ 4) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5
      (mul_nonneg zero_le_two hCc)) pi_pos.le) h9 h13 (mul_nonneg pi_pos.le
      (mul_nonneg (mul_nonneg zero_le_two hCc) (mul_nonneg h14 (pow_nonneg hl0 _))))
  have e : π * (2 * Cc * ((1 + 2 * LD * K₀) * l ^ (kD + 4))) *
        ((2 * K₀ * cη + 4 * Cp) * l ^ 4) =
      (π * (2 * Cc * (1 + 2 * LD * K₀)) * (2 * K₀ * cη + 4 * Cp)) * l ^ (kD + 8) := by
    rw [show kD + 8 = kD + 4 + 4 by ring, pow_add l (kD + 4) 4]; ring
  exact (h15.trans_eq e).trans (mul_le_mul_of_nonneg_right hL (pow_nonneg hl0 _))

end ResParams

open ResParams in
/-- `u.CU.smallest`, Step 4 of Lemma 11.10, from `Residual.DBound`, `Residual.ComparisonDensity`,
Lemma 5.1 and `Residual.Params`. -/
theorem Residual.Smallest.proof_of (hF : Flow.Running.Stmt) : Residual.Smallest.Stmt := by
  intro μ _ Q hμ C₁ hC₁
  have hQ := hμ.nondegenerate
  obtain ⟨kD, AD, hD⟩ := Residual.DBound.proof_of hF Residual.TestsDensity.proof
    Residual.ComparisonSize.proof μ Q hμ C₁ hC₁
  obtain ⟨Cp, hCp, hpar⟩ := Residual.Params.proof_of hF μ Q hμ
  obtain ⟨Cs, cs, hCs, hcs, hser⟩ := BC.Series.proof
  obtain ⟨Ca, ca, hCa, hca, hdif⟩ := BC.Diffusivity.proof
  obtain ⟨δc, Cc, hδc, hCc, hcd⟩ := Residual.ComparisonDensity.proof
  obtain ⟨cη, hcη⟩ : ∃ c : ℝ, c = √(8 * π / Q) := ⟨_, rfl⟩
  have hcη0 : 0 < cη := by rw [hcη]; exact sqrt_pos.2 (by positivity)
  obtain ⟨M0, hM0def⟩ : ∃ c : ℝ, c = 4 * (Cs + Ca) := ⟨_, rfl⟩
  have hM00 : 0 < M0 := by rw [hM0def]; exact mul_pos (by norm_num) (add_pos hCs hCa)
  refine ⟨kD + 8, max AD (max 100 (12 * M0 * cη)), fun A hA => ?_⟩
  simp only [max_le_iff] at hA
  obtain ⟨hAD, hA100, hAc⟩ := hA
  obtain ⟨PD, hD⟩ := hD A hAD
  obtain ⟨P1, hpar⟩ := hpar A (min δc (1 / 1000)) hA100 (lt_min hδc (by norm_num))
  refine ⟨max PD (max P1 400), fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨hPD, hP1, hP400⟩ := hP
  obtain ⟨LD, eD, hLD, heD, hD⟩ := hD Cst P hCst hPD
  obtain ⟨L1, e1, -, he1, hpar⟩ := hpar Cst P hCst hP1
  have ev : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), P * log g⁻¹ ^ 1 * g ^ (1 : ℝ) ≤ 1 :=
    (eventually_log_pow_mul_rpow_le P 1 (a := 1) (b := 0) one_pos).mono
      fun g h => by rwa [rpow_zero] at h
  obtain ⟨e2, he2, h2⟩ := exists_eta_of_eventually ev hQ
  obtain ⟨e3, he3, he3s, he3a, he3b, he3c⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ cs / 2 ∧ e ≤ ca / 2 ∧
      e ≤ 1 / (8 * M0 + 8) ∧ e ≤ 1 := by
    refine ⟨min (cs / 2) (min (ca / 2) (min (1 / (8 * M0 + 8)) 1)), ?_, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩
    refine lt_min (half_pos hcs) (lt_min (half_pos hca) (lt_min ?_ one_pos))
    exact div_pos one_pos (add_pos (mul_pos (by norm_num) hM00) (by norm_num))
  obtain ⟨K₀, hK₀⟩ : ∃ c : ℝ, c = 2 * A ^ 2 * (A * P + 2) ^ 4 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 100).trans hA100
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  obtain ⟨L, hL1, hLa, hLb⟩ : ∃ L : ℝ, 1 ≤ L ∧ 2 * C₁ * K₀ ≤ L ∧
      π * (2 * Cc * (1 + 2 * LD * K₀)) * (2 * K₀ * cη + 4 * Cp) ≤ L :=
    ⟨max 1 (max (2 * C₁ * K₀) _), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨L, min eD (min e1 (min e2 e3)), hL1, lt_min heD (lt_min he1 (lt_min he2 he3)), ?_⟩
  intro η hη R hR hInd r hr κ m b a hdy ha hb hall j x φ hj hx hφ
  obtain ⟨hη0, hη⟩ := hη
  simp only [le_min_iff] at hη
  obtain ⟨nD, n1, n2, n3⟩ := hη
  have hη1 : η ≤ 1 := n3.trans he3c
  have hR1 : 1 ≤ R :=
    (one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1 (by norm_num)).trans hR
  have hr1 : 1 ≤ r := hR1.trans hr.1
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  have hD := hD η ⟨hη0, nD⟩ R hR hInd r hr
  have hreg0 := hpar η ⟨hη0, n1⟩ R hR hInd r hr
  have h2 := h2 η ⟨hη0, n2⟩ r
  rw [pow_one, rpow_one] at h2
  obtain ⟨S, hS⟩ : ∃ S : Scales, S = ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩ := ⟨_, rfl⟩
  have eg : S.g = coupling η Q r := by rw [hS]; rfl
  have eμ : S.μ = μ := by rw [hS]
  have eQ : S.Q = Q := by rw [hS]
  have eη : S.η = η := by rw [hS]
  have eA : S.A = A := by rw [hS]
  have eC : S.Cst = Cst := by rw [hS]
  have eP : S.P = P := by rw [hS]
  have er : S.r = r := by rw [hS]
  rw [← hS] at hD hreg0 hb hall hdy hx ⊢
  rw [← eg] at h2
  have hg : 0 < S.g := hreg0.g_pos
  have hg3 : S.g ≤ 1 / 1000 := hreg0.g_le.trans (min_le_right _ _)
  have hg1 : S.g ≤ 1 := hg3.trans (by norm_num)
  have h1000 : (1000 : ℝ) ≤ (min δc (1 / 1000))⁻¹ :=
    (by norm_num : (1000 : ℝ) = (1 / 1000)⁻¹).le.trans
      (inv_anti₀ (lt_min hδc (by norm_num)) (min_le_right _ _))
  have hl3 : (1000 : ℝ) ≤ log S.g⁻¹ := h1000.trans hreg0.le_log
  have hl1 : 1 ≤ log S.g⁻¹ := le_trans (by norm_num) hl3
  set l := log S.g⁻¹ with hl
  -- the scales
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 / 2) ^ j := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ κ := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (1 / 2) ^ m := ⟨_, rfl⟩
  rw [← ht] at hφ ⊢
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by rw [ht]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hK1 : 1 ≤ K := by rw [hK]; exact one_le_pow₀ (by norm_num)
  have htK : t ≤ K * τ := by
    have h1 : (1 / 2 : ℝ) ^ (j + κ) ≤ (1 / 2) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have e : K * (1 / 2 : ℝ) ^ (j + κ) = t := by
      rw [hK, ht, pow_add, one_div, inv_pow, inv_pow, mul_comm,
        inv_mul_cancel_right₀ (pow_ne_zero _ two_ne_zero)]
    rw [← e, hτ]
    exact mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hK1)
  have hN1 : (1 : ℝ) ≤ S.N := by exact_mod_cast hreg0.odd_N.pos
  have hKK₀ : K ≤ K₀ * l ^ 4 := by
    have h1 : K ≤ 2 * S.M ^ 2 := by rw [hK]; exact hdy.K_lt.le
    have hN : (S.N : ℝ) ≤ (A * P + 2) * l := by
      have h3 := hreg0.N_le
      rw [← hl, eA, eP] at h3
      exact h3.trans ((add_le_add le_rfl (le_mul_of_one_le_right zero_le_two hl1)).trans_eq
        (by ring))
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN 4
    refine h1.trans ?_
    have e : 2 * S.M ^ 2 = 2 * A ^ 2 * (S.N : ℝ) ^ 4 := by rw [Scales.M, eA]; ring
    rw [e, hK₀, mul_assoc (2 * A ^ 2) ((A * P + 2) ^ 4), ← mul_pow (A * P + 2)]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  set E := Real.exp (‖x‖ / 8) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hw0 : 0 ≤ S.weight t := le_trans ht0.le (le_scaleWeight ht0)
  have hlam : S.lam (kD + 8) L = L * l ^ (kD + 8) := rfl
  have hl4 : l ^ 4 ≤ l ^ (kD + 8) := pow_le_pow_right₀ hl1 (by omega)
  rcases le_or_gt (S.g ^ (-(S.P / 4))) S.r with hbig | hsmall
  · -- `r ≥ g^{-P/4}`
    have hrinv : S.r⁻¹ ≤ S.g ^ (S.P / 4) := by
      have h1 := inv_anti₀ (rpow_pos_of_pos hg _) hbig
      rwa [rpow_neg hg.le, inv_inv] at h1
    have hτg : τ ≤ 2 * S.g ^ (S.P / 4) := by
      have h1 := hdy.tau_lt
      rw [max_eq_left hrinv, ← hτ] at h1
      exact h1.le
    have h1 := hb.rhs j x φ (ht ▸ hφ)
    rw [← ht] at h1
    have h3 : Real.exp (‖x‖ / 16) ≤ E := Real.exp_le_exp.2
      (div_le_div_of_nonneg_left (norm_nonneg x) (by norm_num) (by norm_num))
    have hX : t ^ (49 / 50 : ℝ) * S.g ^ (S.P / 400) ≤ S.weight t := by
      have e : S.g ^ (S.P / 400) = (S.g ^ (S.P / 8)) ^ (1 / 50 : ℝ) := by
        rw [← rpow_mul hg.le]; congr 1; ring
      rw [e, Scales.weight]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (rpow_nonneg hg.le _) (le_max_right _ _)
        (by norm_num)) (rpow_nonneg ht0.le _)
    have hK0 : 0 ≤ K := zero_le_one.trans hK1
    have h4 := crude_small (C := C₁) (E := E) (X := S.weight t) hg hg1 (by rw [eP]; exact hP400)
      ht0 hK1 (htK.trans (mul_le_mul_of_nonneg_left hτg hK0)) hC₁.le hE0.le hX
    refine h1.trans ((mul_le_mul_of_nonneg_left h3 ?_).trans (h4.trans ?_))
    · exact mul_nonneg (mul_nonneg hC₁.le (rpow_nonneg hg.le _)) (rpow_nonneg ht0.le _)
    have h5 : 2 * C₁ * K ≤ S.lam (kD + 8) L := by
      have h6 : 2 * C₁ * K ≤ (2 * C₁ * K₀) * l ^ 4 := by
        rw [mul_assoc (2 * C₁)]
        exact mul_le_mul_of_nonneg_left hKK₀ (mul_nonneg zero_le_two hC₁.le)
      rw [hlam]
      exact h6.trans (mul_le_mul hLa hl4 (pow_nonneg (zero_le_one.trans hl1) _)
        (zero_le_one.trans hL1))
    have h7 : 0 ≤ S.lam (kD + 8) L :=
      (mul_nonneg (mul_nonneg zero_le_two hC₁.le) hK0).trans h5
    have h8 : 0 ≤ S.lam (kD + 8) L * √S.g := mul_nonneg h7 (sqrt_nonneg _)
    calc 2 * C₁ * K * √S.g * S.weight t * E
        ≤ S.lam (kD + 8) L * √S.g * S.weight t * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h5 (sqrt_nonneg _)) hw0) hE0.le
      _ = S.lam (kD + 8) L * √S.g * 1 * S.weight t * E := by ring
      _ ≤ S.lam (kD + 8) L * √S.g * (1 + a) * S.weight t * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha) h8) hw0) hE0.le
  · -- `r < g^{-P/4}`: the drift is a completion of the squares of side `τ r`
    have hrinv : S.g ^ (S.P / 4) < S.r⁻¹ := by
      have h1 := inv_strictAnti₀ (by rw [er]; exact hr0) hsmall
      rwa [rpow_neg hg.le, inv_inv] at h1
    have hr0' : 0 < S.r := er ▸ hr0
    have hr1' : 1 ≤ S.r := er ▸ hr1
    have hη0' : 0 < S.η := eη ▸ hη0
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = τ * S.r := ⟨_, rfl⟩
    have hmax : max (S.g ^ (S.P / 4)) S.r⁻¹ = S.r⁻¹ := max_eq_right hrinv.le
    have hτr : S.r⁻¹ ≤ τ := by
      have := hdy.le_tau
      rwa [hmax, ← hτ] at this
    have hτr2 : τ < 2 * S.r⁻¹ := by
      have := hdy.tau_lt
      rwa [hmax, ← hτ] at this
    have hs1 : 1 ≤ s := by
      have := mul_le_mul_of_nonneg_right hτr hr0'.le
      rwa [inv_mul_cancel₀ hr0'.ne', ← hs] at this
    have hs2 : s ≤ 2 := by
      have := mul_le_mul_of_nonneg_right hτr2.le hr0'.le
      rwa [mul_assoc, inv_mul_cancel₀ hr0'.ne', mul_one, ← hs] at this
    have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
    have h2g : 2 ≤ S.g ^ (1 / 40 : ℝ) * S.r := by
      have h1 : (1000 : ℝ) ≤ S.r₀ := h1000.trans hreg0.le_r₀
      have h3 : S.r₀ ≤ S.g ^ (1 / 10 : ℝ) * S.r :=
        Nat.floor_le (mul_nonneg (rpow_nonneg hg.le _) hr0'.le)
      have h4 : S.g ^ (1 / 10 : ℝ) ≤ S.g ^ (1 / 40 : ℝ) :=
        rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
      have h5 := mul_le_mul_of_nonneg_right h4 hr0'.le
      exact ((by norm_num : (2 : ℝ) ≤ 1000).trans (h1.trans h3)).trans h5
    have hslo : max 1 (S.g ^ (S.P / 4) * S.r) ≤ s := by
      refine max_le hs1 ?_
      have h1 := mul_le_mul_of_nonneg_right hrinv.le hr0'.le
      rw [inv_mul_cancel₀ hr0'.ne'] at h1
      exact h1.trans hs1
    obtain ⟨hsr, hgs1, hgs2, -, hdiff, -, -, hNs, hlogs⟩ := hreg0.lengths s hslo (hs2.trans h2g)
    have hP1' : 1 ≤ S.P := by rw [eP]; exact le_trans (by norm_num) hP400
    obtain ⟨hηg, hσg⟩ := strength_small (Cp := Cp) (by rw [eQ]; exact hQ) hη0' hr1' hCp hg hg1
      hP1' (zero_le_one.trans hl1) (by rw [← hl, eP]; exact h2) hsmall hreg0.σ_le
    rw [eQ, ← hcη] at hηg
    have hN24 : 24 ≤ S.N := by
      have a1 : (100 : ℝ) * 1 ≤ S.A * S.P :=
        mul_le_mul (eA ▸ hA100) hP1' zero_le_one (by rw [eA]; exact hA0)
      have a2 : (100 : ℝ) * 1 * 1 ≤ S.A * S.P * l :=
        mul_le_mul a1 hl1 zero_le_one (le_trans (by norm_num) a1)
      have h1 := hreg0.le_N
      rw [← hl] at h1
      have : (24 : ℝ) ≤ S.N :=
        ((by norm_num : (24 : ℝ) ≤ 100 * 1 * 1).trans a2).trans h1
      exact_mod_cast this
    have hηM : M0 * S.η ≤ 1 / 8 := by
      have h1 := n3.trans he3b
      have h3 : M0 * η ≤ M0 * (1 / (8 * M0 + 8)) := mul_le_mul_of_nonneg_left h1 hM00.le
      have h4 : M0 * (1 / (8 * M0 + 8)) ≤ 1 / 8 := by
        rw [mul_one_div, div_le_iff₀ (add_pos (mul_pos (by norm_num) hM00) (by norm_num))]
        linear_combination (zero_le_one' ℝ)
      rw [eη]; exact h3.trans h4
    have hδ : 12 * (M0 * S.η) * (S.N : ℝ) ^ 2 ≤ S.δ := by
      have h1 : M0 * S.η ≤ M0 * (cη * √S.g) := mul_le_mul_of_nonneg_left hηg hM00.le
      have h3 : √S.g ≤ √(S.P * S.g) := sqrt_le_sqrt (le_mul_of_one_le_left hg.le hP1')
      have h4 : 12 * (M0 * S.η) ≤ S.A * √(S.P * S.g) := by
        have h5 : 12 * (M0 * S.η) ≤ (12 * M0 * cη) * √S.g :=
          (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)
        refine h5.trans ?_
        exact mul_le_mul (eA ▸ hAc) h3 (sqrt_nonneg _) (by rw [eA]; exact hA0)
      have h6 : S.A * √(S.P * S.g) * (S.N : ℝ) ^ 2 ≤ S.δ := by
        unfold Scales.δ
        rw [← hl]
        have h7 : 0 ≤ S.A * √(S.P * S.g) * (S.N : ℝ) ^ 2 :=
          mul_nonneg (mul_nonneg (by rw [eA]; exact hA0) (sqrt_nonneg _)) (sq_nonneg _)
        have h8 : 1 ≤ S.Cst * l := one_le_mul_of_one_le_of_one_le (eC ▸ hCst) hl1
        have e : S.A * S.Cst * (S.N : ℝ) ^ 2 * √(S.P * S.g) * l =
            S.A * √(S.P * S.g) * (S.N : ℝ) ^ 2 * (S.Cst * l) := by ring
        rw [e]
        exact le_mul_of_one_le_right h7 h8
      exact (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)).trans h6
    have he3s' : 2 * S.η ≤ cs := by
      rw [eη]; exact (le_div_iff₀' two_pos).1 (n3.trans he3s)
    have he3a' : 2 * S.η ≤ ca := by
      rw [eη]; exact (le_div_iff₀' two_pos).1 (n3.trans he3a)
    have hgs0 : 0 < coupling S.η S.Q s := lt_of_lt_of_le hg hgs1
    rw [hM0def] at hηM hδ
    obtain ⟨hcompl, hρs4⟩ := completion_small (S := S) (b := b) (s := s)
      (by rw [eμ, eQ]; exact hμ) hser hdif hCs hCa hη0' (eη ▸ hη1) he3s' he3a' hηM hs1 hs2
      (by omega) hδ hgs0
      (by linear_combination hgs2 + 2 * hg3) hP1'
    -- the density at the length `r`
    have hlamD : 0 ≤ S.lam kD LD :=
      mul_nonneg (zero_le_one.trans hLD) (pow_nonneg (zero_le_one.trans hl1) _)
    have hρr : ∀ y ∈ Metric.ball x t, |density S.η b S.r (S.r • y)| ≤
        2 * Cc * (1 + 2 * S.lam kD LD * K) * (1 + a) * E * (S.weight t / t) := by
      intro y hy
      have hτ40 : τ ≤ S.g ^ (1 / 40 : ℝ) := by
        refine le_of_mul_le_mul_right ?_ hr0'
        rw [← hs]; exact hs2.trans h2g
      have hDb := (hD b b a τ y ha hb hall (by rw [hmax]; exact hτr) hτ40
        (hs ▸ hcompl (S.r • y))).1
      rw [← hs] at hDb
      have hwt1 : 1 ≤ S.weight t / t := by
        rw [one_le_div ht0]; exact le_scaleWeight ht0
      have hwτ0 : 0 ≤ S.weight τ / τ :=
        div_nonneg (le_trans hτ0.le (le_scaleWeight hτ0)) hτ0.le
      have hey : Real.exp (‖y‖ / 8) ≤ 2 * E := by
        have h6 : ‖y‖ ≤ ‖x‖ + 1 := by
          rw [Metric.mem_ball, dist_eq_norm] at hy
          exact (norm_le_norm_add_norm_sub' y x).trans (add_le_add le_rfl (hy.le.trans ht1))
        have h7 : Real.exp (1 / 8) ≤ 2 := by
          have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8) (by norm_num) (by norm_num)
          exact this.trans (by norm_num)
        calc _ ≤ Real.exp (1 / 8 + ‖x‖ / 8) := Real.exp_le_exp.2
              ((div_le_div_of_nonneg_right h6 (by norm_num)).trans_eq (by ring))
          _ ≤ 2 * E := by
              rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
      obtain ⟨hD0, hD1⟩ := average_small ha hg.le hg1 hlamD hK1 hwt1 hwτ0
        (weight_quot_le (S := S) hg ht0 hτ0 hK1 htK) (Real.exp_pos (‖y‖ / 8)).le hey
        (Real.one_le_exp (by positivity) : 1 ≤ E)
      obtain ⟨D, hDdef⟩ : ∃ D : ℝ,
          D = S.lam kD LD * Real.exp (‖y‖ / 8) * (a * (S.weight τ / τ) + S.g) := ⟨_, rfl⟩
      rw [← hDdef] at hDb hD0 hD1
      have hset : ComparisonSetting S.μ S.Q S.η S.P S.N S.δ s S.r (S.r • y) b b D :=
        { eta_pos := hη0'
          one_le := hs1
          le := (le_mul_of_one_le_left hs0.le one_le_two).trans hsr
          odd := hreg0.odd_N
          three_le := by omega
          delta_pos := hreg0.δ_pos
          delta_le := hreg0.δ_le.trans ((min_le_right _ _).trans (by norm_num))
          diffusivity := hdiff
          completion := hcompl _
          large := hN24
          log_le := hlogs
          average := hDb }
      have h1 := hcd S.μ S.Q S.η S.P S.N S.δ s S.r (S.r • y) b b D hset
        (hreg0.δ_le.trans (min_le_left _ _)) (S.r • y) (fun i => by
          rw [sub_self, abs_zero]; positivity)
      have h3 : density S.η b s (S.r • y) ≤ 2 := by
        have := (abs_le.1 (hρs4 (S.r • y))).2
        exact (sub_le_iff_le_add.1 this).trans (by norm_num)
      have h4 : 0 ≤ density S.η b S.r (S.r • y) := ENNReal.toReal_nonneg
      rw [abs_of_nonneg h4]
      have h9 : density S.η b S.r (S.r • y) ≤ Cc * (1 + D) * 2 :=
        h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hCc.le (add_nonneg zero_le_one hD0)))
      have h10 := mul_le_mul_of_nonneg_left hD1 (mul_nonneg zero_le_two hCc.le)
      have e1 : Cc * (1 + D) * 2 = 2 * Cc * (1 + D) := by ring
      have e2 : 2 * Cc * ((1 + 2 * S.lam kD LD * K) * ((1 + a) * E * (S.weight t / t))) =
          2 * Cc * (1 + 2 * S.lam kD LD * K) * (1 + a) * E * (S.weight t / t) := by ring
      exact h9.trans (e1.le.trans (h10.trans_eq e2))
    have hK0 : 0 ≤ K := zero_le_one.trans hK1
    have hB0 : 0 ≤ 2 * Cc * (1 + 2 * S.lam kD LD * K) * (1 + a) * E * (S.weight t / t) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCc.le)
        (add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two hlamD) hK0)))
        (add_nonneg zero_le_one ha)) hE0.le) (div_nonneg hw0 ht0.le)
    have h1 := abs_rhs_le hφ ht0 hr0'.le hη0'.le hB0 hρr
    have hrt : S.r * t ≤ 2 * K := by
      have h3 := mul_le_mul_of_nonneg_left htK hr0'.le
      have e : S.r * (K * τ) = K * s := by rw [hs]; ring
      have h4 := mul_le_mul_of_nonneg_left hs2 hK0
      exact (h3.trans (e.le.trans h4)).trans_eq (mul_comm _ _)
    have h3 := small_arith (a := a) (w := S.weight t) (t := t) (r := S.r) (η := S.η)
      (σ1 := |S.σ - 1|) (g := S.g) (K := K) (E := E) (lam := S.lam kD LD) (Cc := Cc) (cη := cη)
      (Cp := Cp) ht0 hw0 ha hE0.le hη0'.le hlamD hK1 hCc.le hrt hηg hσg
    refine h1.trans (h3.trans ?_)
    have h4 : π * (2 * Cc * (1 + 2 * S.lam kD LD * K)) * (2 * K * cη + 4 * Cp) ≤
        S.lam (kD + 8) L := by
      rw [hlam]
      exact constant_small (kD := kD) hCc.le (zero_le_one.trans hLD) hK0 hK₀0 hcη0.le hCp.le hl1
        hKK₀ hLb
    have h16 : 0 ≤ √S.g * (1 + a) * S.weight t * E :=
      mul_nonneg (mul_nonneg (mul_nonneg (sqrt_nonneg _)
        (add_nonneg zero_le_one ha)) hw0) hE0.le
    have h17 := mul_le_mul_of_nonneg_right h4 h16
    simpa only [mul_assoc] using h17

end PlanarDrift
