module

public import PlanarDrift.Statements.Elliptic.Small
public import PlanarDrift.Statements.Elliptic.Gauge
import PlanarDrift.Proofs.Elliptic.NormsGrid.L2
import PlanarDrift.Proofs.Elliptic.SmallB.Scales
import PlanarDrift.Proofs.Model.SetupSpace

/-! Target `BC.ResidualTail.Stmt`: clause (R) of the induction statement for `1 ≤ r ≤ η^{-2/5}`,
§5.1, from the bound of the linear part `BC.LinearResidual` and `BC.Remainder`. The second
moment is the integral of the tail. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace SmallB

theorem holderNorm_add_le {E : Type*} [NormedAddCommGroup E] (α : ℝ) (z : Plane) (l : ℝ)
    (f g : Plane → E) :
    holderNorm α z l (fun x => f x + g x) ≤ holderNorm α z l f + holderNorm α z l g := by
  have h1 : ⨆ x ∈ openSquare z l, ‖f x + g x‖ₑ ≤
      (⨆ x ∈ openSquare z l, ‖f x‖ₑ) + ⨆ x ∈ openSquare z l, ‖g x‖ₑ :=
    iSup₂_le fun x hx => (enorm_add_le _ _).trans (add_le_add
      (le_iSup₂ (f := fun x (_ : x ∈ openSquare z l) => ‖f x‖ₑ) x hx)
      (le_iSup₂ (f := fun x (_ : x ∈ openSquare z l) => ‖g x‖ₑ) x hx))
  have h2 (f : Plane → E) {x y : Plane} (hx : x ∈ openSquare z l) (hy : y ∈ openSquare z l) :
      ‖f x - f y‖ₑ / ‖x - y‖ₑ ^ α ≤
        ⨆ x ∈ openSquare z l, ⨆ y ∈ openSquare z l, ‖f x - f y‖ₑ / ‖x - y‖ₑ ^ α :=
    (le_iSup₂ (f := fun y (_ : y ∈ openSquare z l) => ‖f x - f y‖ₑ / ‖x - y‖ₑ ^ α) y hy).trans
      (le_iSup₂ (f := fun x (_ : x ∈ openSquare z l) =>
        ⨆ y ∈ openSquare z l, ‖f x - f y‖ₑ / ‖x - y‖ₑ ^ α) x hx)
  have h3 : ⨆ x ∈ openSquare z l, ⨆ y ∈ openSquare z l,
      ‖(f x + g x) - (f y + g y)‖ₑ / ‖x - y‖ₑ ^ α ≤
      (⨆ x ∈ openSquare z l, ⨆ y ∈ openSquare z l, ‖f x - f y‖ₑ / ‖x - y‖ₑ ^ α) +
        ⨆ x ∈ openSquare z l, ⨆ y ∈ openSquare z l, ‖g x - g y‖ₑ / ‖x - y‖ₑ ^ α := by
    refine iSup₂_le fun x hx => iSup₂_le fun y hy =>
      le_trans ?_ (add_le_add (h2 f hx hy) (h2 g hx hy))
    rw [ENNReal.div_add_div_same, add_sub_add_comm]
    exact ENNReal.div_le_div_right (enorm_add_le _ _) _
  unfold holderNorm
  refine (add_le_add h1 (mul_le_mul' le_rfl h3)).trans_eq ?_
  rw [mul_add]
  exact add_add_add_comm _ _ _ _

/-- The Hölder norm of a bounded Lipschitz function. -/
theorem holderNorm_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] {α l : ℝ} {z : Plane}
    (hl : 0 < l) (h0 : 0 ≤ α) (h1 : α ≤ 1) {F : Plane → E} {M Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hM : ∀ x, ‖F x‖ ≤ M) (hF : ∀ x y, ‖F x - F y‖ ≤ Λ * ‖x - y‖) :
    holderNorm α z l F ≤ ENNReal.ofReal (M + 2 * Λ * l) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [ENNReal.ofReal_add hM0 (by positivity)]
  refine add_le_add (iSup₂_le fun x _ => ?_) ?_
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM x)
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hn : 0 < ‖x - y‖ := by simpa [sub_eq_zero] using hxy
  have hd := NormsGrid.norm_sub_le_of_mem_openSquare hx hy
  rw [← ofReal_norm, ← ofReal_norm (x - y), ENNReal.ofReal_rpow_of_pos hn,
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : ‖x - y‖ = ‖x - y‖ ^ (1 - α) * ‖x - y‖ ^ α := by
    rw [← Real.rpow_add hn, sub_add_cancel, Real.rpow_one]
  have e2 : 2 * l = (2 * l) ^ (1 - α) * (2 * l) ^ α := by
    rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
  have h1' : 0 ≤ 1 - α := by linarith
  have e3 : ‖F x - F y‖ / ‖x - y‖ ^ α ≤ Λ * (2 * l) ^ (1 - α) := by
    rw [div_le_iff₀ (by positivity)]
    refine (hF x y).trans ?_
    calc Λ * ‖x - y‖ = Λ * ‖x - y‖ ^ (1 - α) * ‖x - y‖ ^ α := by rw [mul_assoc, ← e1]
      _ ≤ _ := by gcongr
  calc l ^ α * (‖F x - F y‖ / ‖x - y‖ ^ α)
      ≤ (2 * l) ^ α * (Λ * (2 * l) ^ (1 - α)) := by gcongr; linarith
    _ = Λ * ((2 * l) ^ (1 - α) * (2 * l) ^ α) := by ring
    _ = 2 * Λ * l := by rw [← e2]; ring

/-- The mean of a function whose tail is `e^{-n}` at the integers. The function and the events need
not be measurable. -/
theorem lintegral_le_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ≥0∞} (h : ∀ n : ℕ, 1 ≤ n → μ {ω | (n : ℝ≥0∞) < X ω} ≤
      ENNReal.ofReal (Real.exp (-n))) : ∫⁻ ω, X ω ∂μ ≤ 2 := by
  set A : ℕ → Set Ω := fun n => toMeasurable μ {ω | ((n + 1 : ℕ) : ℝ≥0∞) < X ω} with hA
  have hAm (n : ℕ) : MeasurableSet (A n) := measurableSet_toMeasurable _ _
  have hle (ω : Ω) : X ω ≤ 1 + ∑' n, (A n).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    refine ENNReal.le_of_forall_nnreal_lt fun x hx => ?_
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊x⌋₊ := ⟨_, rfl⟩
    have h1 : (x : ℝ≥0∞) ≤ 1 + N := by
      have := (Nat.lt_floor_add_one x).le
      rw [← hN, add_comm] at this
      exact_mod_cast this
    refine h1.trans (add_le_add le_rfl ?_)
    have h2 : ∑ n ∈ Finset.range N, (A n).indicator (fun _ => (1 : ℝ≥0∞)) ω = N := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) fun n hn => ?_]
      · simp
      refine indicator_of_mem (subset_toMeasurable μ _ ?_) _
      refine lt_of_le_of_lt ?_ hx
      have h3 : n + 1 ≤ N := Finset.mem_range.1 hn
      have h4 : ((n + 1 : ℕ) : NNReal) ≤ x :=
        (Nat.cast_le.2 (h3.trans hN.le)).trans (Nat.floor_le zero_le)
      exact_mod_cast h4
    rw [← h2]
    exact ENNReal.sum_le_tsum _
  have he : Real.exp (-1) ≤ 2⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc ∫⁻ ω, X ω ∂μ ≤ ∫⁻ ω, (1 + ∑' n, (A n).indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂μ :=
        lintegral_mono hle
    _ = 1 + ∑' n, μ (A n) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun n => (measurable_const.indicator (hAm n)).aemeasurable]
        simp only [lintegral_indicator (hAm _), setLIntegral_const, one_mul]
    _ ≤ 1 + ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
        refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun n => ?_)
        rw [measure_toMeasurable]
        refine (h (n + 1) (by omega)).trans ?_
        have h5 : Real.exp (-((n + 1 : ℕ) : ℝ)) = Real.exp (-1) ^ (n + 1) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [h5, ENNReal.ofReal_pow (Real.exp_pos _).le]
        refine pow_le_pow_left' ?_ _
        refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    _ = 2 := by
        rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_add_one_eq_two]

/-- The residual is its linear part up to `Cη` in the norm of `C^{.99}`. -/
theorem residualNorm_le {μ : Measure Drift} {η r C : ℝ} {b : Drift} (hC : 0 ≤ C) (hη : 0 < η)
    (hr : 0 < r) (hηr : (η * r) ^ 2 ≤ η) (hR : ContDiff ℝ 1 (residual η b r))
    (hL : ContDiff ℝ 1 (linearResidual μ η r b))
    (h : ∀ x : Plane, ‖r • (residual η b r x - linearResidual μ η r b x)‖ ≤
        C * (η + (η * r) ^ 2) ∧
      ‖r ^ 2 • (fderiv ℝ (residual η b r) x - fderiv ℝ (linearResidual μ η r b) x)‖ ≤
        C * (η + (η * r) ^ 2)) (z : Plane) :
    residualNorm η r z b ≤ (holderNorm (99 / 100) z r fun x => r • linearResidual μ η r b x) +
      ENNReal.ofReal (6 * C * η) := by
  have hle : C * (η + (η * r) ^ 2) ≤ 2 * C * η := by nlinarith
  have dR := hR.differentiable one_ne_zero
  have dL := hL.differentiable one_ne_zero
  set G : Plane → Plane := fun x => residual η b r x - linearResidual μ η r b x with hG
  have hG' (x : Plane) : ‖fderiv ℝ G x‖ ≤ 2 * C * η / r ^ 2 := by
    have h1 := (h x).2.trans hle
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    rw [hG, fderiv_fun_sub (dR x) (dL x), le_div_iff₀ (by positivity)]
    linarith
  have hlip (x y : Plane) : ‖r • G x - r • G y‖ ≤ 2 * C * η / r * ‖x - y‖ := by
    have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := G)
      (fun x _ => (dR x).fun_sub (dL x)) (fun x _ => hG' x) (mem_univ y) (mem_univ x)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    refine (mul_le_mul_of_nonneg_left h1 hr.le).trans_eq ?_
    field_simp
  have h2 := holderNorm_le_of_lipschitz (z := z) (α := 99 / 100) hr (by norm_num) (by norm_num)
    (F := fun x => r • G x) (by positivity) (fun x => (h x).1.trans hle) hlip
  have h3 : 2 * C * η + 2 * (2 * C * η / r) * r = 6 * C * η := by field_simp; ring
  rw [h3] at h2
  refine le_trans (le_of_eq ?_) ((holderNorm_add_le _ _ _ _ _).trans (add_le_add le_rfl h2))
  unfold residualNorm
  congr 1
  funext x
  rw [← smul_add, hG, add_sub_cancel]

end SmallB

open SmallB

/-- Clause (R) for small scales, §5.1. -/
theorem BC.ResidualTail.proof_of (hL : BC.LinearResidual.Stmt) (hR : BC.Remainder.Stmt)
    (hD : Gauge.Divergence.Stmt) : BC.ResidualTail.Stmt := by
  obtain ⟨C₁, hC₁, hL⟩ := hL
  obtain ⟨C₂, c, hC₂, hc, hR⟩ := hR
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨η₀, hη₀, hs⟩ := exists_scales hQ hc 0
  set K := max 1 ((C₁ + 6 * C₂) * √(8 * Real.pi / Q)) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  refine ⟨2 * K ^ 2, η₀, by nlinarith, hη₀, fun η r hη hη0 hr hrη z => ?_⟩
  obtain ⟨s1, s2, hg, s4, -, -, -⟩ := hs η r hη hη0 hr hrη
  set g := coupling η Q r with hgdef
  have hr0 : 0 < r := one_pos.trans_le hr
  have tail (q : ℝ) (hq : 1 ≤ q) : μ {b | ENNReal.ofReal (K * √(q * g)) < residualNorm η r z b} ≤
      ENNReal.ofReal (Real.exp (-q)) := by
    refine (measure_mono fun b hb => ?_).trans (hL μ Q η r hμ hη hr0 z q hq)
    by_contra hb'
    rw [mem_ofPred_eq, not_lt] at hb'
    obtain ⟨cL, hb2⟩ := hR μ Q η r hμ hη hr s1 b
    have h1 := residualNorm_le hC₂.le hη hr0 s2
      (hD η r b hη.le hr0 b.measurable_coe b.norm_value_le).1 cL hb2 z
    refine (not_le_of_gt hb) (h1.trans ((add_le_add hb' le_rfl).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq1 : 1 ≤ √q := Real.one_le_sqrt.2 hq
    calc C₁ * η * √q + 6 * C₂ * η ≤ C₁ * η * √q + 6 * C₂ * η * √q := by
          have := le_mul_of_one_le_right (by positivity : 0 ≤ 6 * C₂ * η) hq1
          linarith
      _ = (C₁ + 6 * C₂) * √q * η := by ring
      _ ≤ (C₁ + 6 * C₂) * √q * (√(8 * Real.pi / Q) * √g) := by gcongr
      _ = (C₁ + 6 * C₂) * √(8 * Real.pi / Q) * √(q * g) := by
          rw [Real.sqrt_mul (by linarith)]; ring
      _ ≤ K * √(q * g) := by gcongr; exact le_max_right _ _
  constructor
  · intro q hq
    refine (measure_mono fun b hb => ?_).trans (tail q hq)
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hb
    gcongr
    nlinarith
  · set a := ENNReal.ofReal (K ^ 2 * g) with ha
    have ha0 : a ≠ 0 := by
      rw [ha, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hat : a ≠ ∞ := ENNReal.ofReal_ne_top
    have h1 : ∫⁻ b, residualNorm η r z b ^ 2 / a ∂μ ≤ 2 := by
      refine lintegral_le_two fun n hn => ?_
      refine (measure_mono fun b hb => ?_).trans (tail n (by exact_mod_cast hn))
      by_contra hb'
      rw [mem_ofPred_eq, not_lt] at hb'
      refine (not_le_of_gt hb) (ENNReal.div_le_of_le_mul ?_)
      refine (pow_le_pow_left' hb' 2).trans_eq ?_
      rw [← ENNReal.ofReal_pow (by positivity), ha, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      congr 1; ring
    calc ∫⁻ b, residualNorm η r z b ^ 2 ∂μ = ∫⁻ b, a * (residualNorm η r z b ^ 2 / a) ∂μ := by
          refine lintegral_congr fun b => ?_
          rw [ENNReal.mul_div_cancel ha0 hat]
      _ = a * ∫⁻ b, residualNorm η r z b ^ 2 / a ∂μ := lintegral_const_mul' _ _ hat
      _ ≤ a * 2 := by gcongr
      _ = ENNReal.ofReal (2 * K ^ 2 * g) := by
          rw [ha, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

end PlanarDrift
