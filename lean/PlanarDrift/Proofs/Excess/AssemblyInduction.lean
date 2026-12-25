module

public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Statements.Density.Main
public import PlanarDrift.Statements.Elliptic.Gauge
public import PlanarDrift.Statements.Elliptic.Small
public import PlanarDrift.Statements.Excess.Main
public import PlanarDrift.Statements.Residual.Main
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Assembly of Theorem 4.1 (§4.6) from Proposition 4.2, Proposition 4.10, Proposition 4.11 and
p.moments. The
constants of the propositions do not depend on `C_*`, so `C_*` can be chosen after them. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PlanarDrift

lemma Induction.mono {μ : Measure Drift} {Q η Cst P R R' : ℝ} (h : Induction μ Q η Cst P R)
    (hR : R' ≤ R) : Induction μ Q η Cst P R' := fun r hr => h r ⟨hr.1, hr.2.trans hR⟩

/-- `y² ≤ g (1 + #{n < N : y > ((n+1) g)^{1/2}})` for `y² ≤ (N+1) g`. -/
lemma sq_le_count {y g : ℝ} (hy : 0 ≤ y) (hg : 0 < g) (N : ℕ) (h : y ^ 2 ≤ (N + 1 : ℕ) * g) :
    y ^ 2 ≤ g + ∑ n ∈ Finset.range N, if √(n + 1 : ℕ) * √g < y then g else 0 := by
  have key : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * g < y ^ 2 → √(n + 1 : ℕ) * √g < y := fun n hn => by
    rw [← Real.sqrt_mul (by positivity)]
    have hy' : y ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero] at hn
      exact hn.not_ge (by positivity)
    exact (Real.sqrt_lt' (hy.lt_of_ne' hy')).2 hn
  induction N with
  | zero => simpa using h
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hN : y ^ 2 ≤ (N + 1 : ℕ) * g
    · have h1 := ih hN
      have h2 : 0 ≤ if √(N + 1 : ℕ) * √g < y then g else 0 := by
        split_ifs <;> linarith only [hg]
      linarith only [h1, h2]
    · push Not at hN
      have h1 : ∀ n ∈ Finset.range N, (if √(n + 1 : ℕ) * √g < y then g else 0) = g := by
        intro n hn
        rw [ite_eq_left (key n (lt_of_le_of_lt ?_ hN))]
        have : (n + 1 : ℕ) ≤ N + 1 := by have := Finset.mem_range.1 hn; omega
        gcongr
      rw [Finset.sum_congr rfl h1, ite_eq_left (key N hN)]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast at h ⊢
      linarith only [h]

/-- `∑_{n < N} e^{-c(n+1)} ≤ 1/c`. -/
lemma sum_exp_le {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ n ∈ Finset.range N, Real.exp (-(c * (n + 1 : ℕ))) ≤ 1 / c := by
  have h : ∀ n : ℕ, Real.exp (-(c * (n + 1 : ℕ))) = Real.exp (-c) * Real.exp (-c) ^ n := fun n => by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hq1 : Real.exp (-c) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith only [hc])
  have hq0 := Real.exp_pos (-c)
  simp only [h, ← Finset.mul_sum]
  have h1 : ∑ n ∈ Finset.range N, Real.exp (-c) ^ n ≤ (1 - Real.exp (-c))⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq0.le hq1]
    exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ fun _ _ => by positivity
  have h2 : c * Real.exp (-c) ≤ 1 - Real.exp (-c) := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp c) hq0.le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_mul, one_mul] at this
    linarith only [this]
  calc _ ≤ Real.exp (-c) * (1 - Real.exp (-c))⁻¹ := by gcongr
    _ ≤ 1 / c := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith only [hq1]) hc]
      linarith only [h2]

/-- The second moment on the event where the tail bound is sufficient, §4.6. -/
lemma lintegral_sq_le_of_tail {μ : Measure Drift} [IsProbabilityMeasure μ] {Y : Drift → ℝ≥0∞}
    (hY : Measurable Y) {g C c e : ℝ} (hg : 0 < g) (hC : 0 < C) (hc : 0 < c) (he : 0 ≤ e)
    (h : ∀ T : ℝ, 0 ≤ T → μ {b | ENNReal.ofReal (T * √g) < Y b} ≤
      ENNReal.ofReal (C * Real.exp (-(c * T ^ 2)) + e)) (N : ℕ) :
    ∫⁻ b in {b | Y b ≤ ENNReal.ofReal (√((N + 1 : ℕ) * g))}, Y b ^ 2 ∂μ ≤
      ENNReal.ofReal (g * (1 + C / c + N * e)) := by
  set A : ℕ → Set Drift := fun n => {b | ENNReal.ofReal (√(n + 1 : ℕ) * √g) < Y b} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n => measurableSet_lt measurable_const hY
  have pt : ∀ b ∈ {b | Y b ≤ ENNReal.ofReal (√((N + 1 : ℕ) * g))}, Y b ^ 2 ≤
      ENNReal.ofReal g + ∑ n ∈ Finset.range N, (A n).indicator (fun _ => ENNReal.ofReal g) b := by
    intro b hb
    have hb : Y b ≤ ENNReal.ofReal (√((N + 1 : ℕ) * g)) := hb
    have hfin : Y b ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
    set y := (Y b).toReal with hy
    have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
    have hYy : Y b = ENNReal.ofReal y := (ENNReal.ofReal_toReal hfin).symm
    have h1 : y ^ 2 ≤ (N + 1 : ℕ) * g := by
      rw [hYy, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hb
      calc y ^ 2 ≤ √((N + 1 : ℕ) * g) ^ 2 := pow_le_pow_left₀ hy0 hb 2
        _ = _ := Real.sq_sqrt (by positivity)
    have h2 := ENNReal.ofReal_le_ofReal (sq_le_count hy0 hg N h1)
    rw [ENNReal.ofReal_add hg.le (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs <;> positivity)] at h2
    rw [hYy, ← ENNReal.ofReal_pow hy0]
    refine h2.trans (add_le_add le_rfl (Finset.sum_le_sum fun n _ => ?_))
    by_cases hn : √(n + 1 : ℕ) * √g < y
    · have : b ∈ A n := by
        change _ < Y b
        rw [hYy]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hn
      rw [ite_eq_left hn, Set.indicator_of_mem this]
    · rw [ite_eq_right hn]; simp
  have hm : MeasurableSet {b | Y b ≤ ENNReal.ofReal (√((N + 1 : ℕ) * g))} :=
    measurableSet_le hY measurable_const
  calc _ ≤ ∫⁻ b in {b | Y b ≤ ENNReal.ofReal (√((N + 1 : ℕ) * g))}, (ENNReal.ofReal g +
        ∑ n ∈ Finset.range N, (A n).indicator (fun _ => ENNReal.ofReal g) b) ∂μ :=
        setLIntegral_mono' hm pt
    _ ≤ ∫⁻ b, (ENNReal.ofReal g +
        ∑ n ∈ Finset.range N, (A n).indicator (fun _ => ENNReal.ofReal g) b) ∂μ :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal g + ∑ n ∈ Finset.range N, ENNReal.ofReal g * μ (A n) := by
        rw [lintegral_add_left measurable_const, lintegral_finsetSum _
          (fun n _ => measurable_const.indicator (hAm n))]
        simp [lintegral_indicator, hAm]
    _ ≤ ENNReal.ofReal g + ∑ n ∈ Finset.range N, ENNReal.ofReal g *
          ENNReal.ofReal (C * Real.exp (-(c * (n + 1 : ℕ))) + e) := by
        gcongr with n _
        have := h (√(n + 1 : ℕ)) (Real.sqrt_nonneg _)
        rwa [Real.sq_sqrt (by positivity)] at this
    _ = ENNReal.ofReal (g * (1 + ∑ n ∈ Finset.range N,
          (C * Real.exp (-(c * (n + 1 : ℕ))) + e))) := by
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
          ← ENNReal.ofReal_mul hg.le, ← ENNReal.ofReal_add hg.le (mul_nonneg hg.le
            (Finset.sum_nonneg fun _ _ => by positivity)), mul_add, mul_one]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hg.le)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have := mul_le_mul_of_nonneg_left (sum_exp_le hc N) hC.le
        rw [mul_one_div] at this
        linarith only [this]

/-- The part of the second moment outside the event, §4.6, with Young's inequality in place of
the Cauchy–Schwarz inequality. -/
lemma lintegral_sq_compl_le {μ : Measure Drift} {Y : Drift → ℝ≥0∞} (hY : Measurable Y) {g B a : ℝ}
    (hg : 0 < g) {A : Set Drift}
    (h4 : ∫⁻ b, Y b ^ (4 : ℝ) ∂μ ≤ ENNReal.ofReal (g ^ (-B))) (hμ : μ A ≤ ENNReal.ofReal a)
    (hag : g ^ (-(B + 1)) * a ≤ g) : ∫⁻ b in A, Y b ^ 2 ∂μ ≤ ENNReal.ofReal (2 * g) := by
  set l := ENNReal.ofReal (g ^ (B + 1)) with hl
  set m := ENNReal.ofReal (g ^ (-(B + 1))) with hm
  have hlm : l * m = 1 := by
    rw [hl, hm, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hg]; simp
  have pt : ∀ b, Y b ^ 2 ≤ l * Y b ^ (4 : ℝ) + m := by
    intro b
    rcases le_total (Y b ^ 2) m with h | h
    · exact h.trans le_add_self
    · refine le_trans ?_ le_self_add
      have e : Y b ^ (4 : ℝ) = Y b ^ 2 * Y b ^ 2 := by
        rw [← pow_add]; exact_mod_cast ENNReal.rpow_natCast (Y b) 4
      calc Y b ^ 2 = l * m * Y b ^ 2 := by rw [hlm, one_mul]
        _ ≤ l * Y b ^ 2 * Y b ^ 2 := by gcongr
        _ = _ := by rw [e, mul_assoc]
  have hYm : Measurable fun b => l * Y b ^ (4 : ℝ) := (hY.pow_const _).const_mul l
  calc _ ≤ ∫⁻ b in A, (l * Y b ^ (4 : ℝ) + m) ∂μ := lintegral_mono fun b => pt b
    _ = (∫⁻ b in A, l * Y b ^ (4 : ℝ) ∂μ) + m * μ A := by
        rw [lintegral_add_left hYm]; simp
    _ ≤ l * ENNReal.ofReal (g ^ (-B)) + m * ENNReal.ofReal a := by
        gcongr
        rw [lintegral_const_mul _ (hY.pow_const _)]
        gcongr
        exact (setLIntegral_le_lintegral _ _).trans h4
    _ ≤ ENNReal.ofReal g + ENNReal.ofReal g := by
        rw [hl, hm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        rw [← Real.rpow_add hg]; simp
    _ = _ := by rw [← ENNReal.ofReal_add hg.le hg.le]; congr 1; ring

/-- "`η` is small" in the induction step: `C₁`, `c₁` are the constants of Proposition 4.10, `C₂`,
`c₂`
those of Proposition 4.11, `B` the exponent of p.moments. -/
structure StepSmall (C₁ c₁ C₂ c₂ B P Cst g : ℝ) : Prop where
  pos : 0 < g
  log_ge : 1 ≤ Real.log g⁻¹
  half : g ^ P ≤ 1 / 2
  count : (3 * P / c₁ * Real.log g⁻¹ + 1) * g ^ (3 * P) ≤ 1
  tail : g ^ (-(B + 1)) * ((C₁ + 1) * g ^ (3 * P)) ≤ g
  excess_log : 2 * C₂ ≤ Cst * Real.log g⁻¹
  excess_exp : 8 * C₂ ^ 2 ≤ c₂ * Real.log g⁻¹
  excess_const : (C₂ + 2) * g ^ (P + 1) ≤ g ^ P

lemma eventually_stepSmall {C₁ c₁ C₂ c₂ B P Cst : ℝ} (hc₂ : 0 < c₂) (hP : 1 ≤ P)
    (hPB : B + 2 ≤ P) (hCst : 1 ≤ Cst) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), StepSmall C₁ c₁ C₂ c₂ B P Cst g := by
  filter_upwards [eventually_pos, eventually_le_log_inv 1,
    eventually_const_mul_rpow_le 1 (by linarith : 0 < P) (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_log_pow_mul_rpow_le (3 * P / c₁) 1 (by linarith : 1 < 3 * P),
    eventually_le (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_const_mul_rpow_le_rpow (C₁ + 1) (by linarith : B + 2 < 3 * P),
    eventually_le_log_inv (2 * C₂), eventually_le_log_inv (8 * C₂ ^ 2 / c₂),
    eventually_const_mul_rpow_le_rpow (C₂ + 2) (by linarith : P < P + 1)]
    with g h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨h1, h2, by simpa using h3, ?_, ?_, ?_, ?_, h9⟩
  · have : g ^ (3 * P) ≤ 1 / 2 := by
      calc g ^ (3 * P) ≤ g ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge h1 (by linarith only [h5]) (by linarith only [hP])
        _ ≤ 1 / 2 := by simpa using h5
    rw [pow_one, Real.rpow_one] at h4
    linarith only [h4, this, h5]
  · calc g ^ (-(B + 1)) * ((C₁ + 1) * g ^ (3 * P)) ≤ g ^ (-(B + 1)) * g ^ (B + 2) := by gcongr
      _ = g := by rw [← Real.rpow_add h1]; ring_nf; simp
  · exact h7.trans (le_mul_of_one_le_left (zero_le_one.trans h2) hCst)
  · rw [div_le_iff₀ hc₂] at h8; linarith only [h8]

/-- The induction step for one length, §4.6. -/
lemma inductionAt_of {μ : Measure Drift} [IsProbabilityMeasure μ] {Q η Cst P r : ℝ}
    {C₁ c₁ C₂ c₂ B : ℝ} (hmeas : ∀ x, Measurable (residualNorm η r x))
    (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hC₂ : 0 < C₂) (hc₂ : 0 < c₂) (hP : 1 ≤ P) (hCst : 1 ≤ Cst)
    (hCst1 : 1 + |Real.log (2 * C₁)| ≤ c₁ * Cst ^ 2) (hCst2 : C₁ / c₁ + 4 ≤ Cst)
    (hs : StepSmall C₁ c₁ C₂ c₂ B P Cst (coupling η Q r))
    (hres : ∀ (x : Plane) (T : ℝ), 0 ≤ T →
      μ {b | ENNReal.ofReal (T * √(coupling η Q r)) < residualNorm η r x b} ≤
        ENNReal.ofReal (C₁ * Real.exp (-(c₁ * T ^ 2)) + coupling η Q r ^ (3 * P)))
    (hex : ∀ (x : Plane) (T : ℝ), 0 ≤ T →
      μ {b | ENNReal.ofReal (C₂ * (1 + T) * √(coupling η Q r)) < gaugeExcess μ η r x r b} ≤
        ENNReal.ofReal (C₂ * Real.exp (-(c₂ * T ^ 2)) + 2 * coupling η Q r ^ (P + 1)))
    (hmom : ∀ x : Plane, ∫⁻ b, residualNorm η r x b ^ (4 : ℝ) ∂μ ≤
      ENNReal.ofReal (coupling η Q r ^ (-B))) : InductionAt μ Q η Cst P r := by
  obtain ⟨hg, hL, h2, h3, h4, h5, h6, h7⟩ := hs
  set g := coupling η Q r with hgdef
  set L := Real.log g⁻¹ with hLdef
  have hgL : ∀ a : ℝ, g ^ a = Real.exp (-(a * L)) := fun a => by
    rw [Real.rpow_def_of_pos hg, hLdef, Real.log_inv]; congr 1; ring
  refine ⟨fun x q hq1 hq2 => ?_, fun x => ?_, fun x => ?_⟩
  · have e : Cst * √(q * g) = Cst * √q * √g := by
      rw [Real.sqrt_mul (zero_le_one.trans hq1)]; ring
    rw [e]
    refine (hres x _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have a1 : C₁ * Real.exp (-(c₁ * (Cst * √q) ^ 2)) ≤ Real.exp (-q) / 2 := by
      rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hq1)]
      have : Real.log (2 * C₁) + -(c₁ * (Cst ^ 2 * q)) ≤ -q := by
        have h8 := le_abs_self (Real.log (2 * C₁))
        have h9 := abs_nonneg (Real.log (2 * C₁))
        have := mul_le_mul_of_nonneg_right hCst1 (by linarith : (0 : ℝ) ≤ q)
        linarith only [h8, mul_le_mul_of_nonneg_left hq1 h9, this]
      have h8 := Real.exp_le_exp.2 this
      rw [Real.exp_add, Real.exp_log (by positivity)] at h8
      linarith only [h8]
    have a2 : g ^ (3 * P) ≤ Real.exp (-q) / 2 := by
      have e1 : g ^ (3 * P) = g ^ (2 * P) * g ^ P := by rw [← Real.rpow_add hg]; congr 1; ring
      have e2 : g ^ (2 * P) ≤ Real.exp (-q) := by
        rw [hgL]; exact Real.exp_le_exp.2 (by linarith only [hq2])
      rw [e1, div_eq_mul_one_div]
      gcongr
    linarith only [a1, a2]
  · set N := ⌈3 * P / c₁ * L⌉₊ with hN
    set A := {b | residualNorm η r x b ≤ ENNReal.ofReal (√((N + 1 : ℕ) * g))} with hA
    have hAm : MeasurableSet A := measurableSet_le (hmeas x) measurable_const
    have hN1 : 3 * P / c₁ * L ≤ N := Nat.le_ceil _
    have hN2 : (N : ℝ) ≤ 3 * P / c₁ * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have i1 := lintegral_sq_le_of_tail (hmeas x) hg hC₁ hc₁ (e := g ^ (3 * P)) (by positivity)
      (hres x) N
    have hAc : μ Aᶜ ≤ ENNReal.ofReal ((C₁ + 1) * g ^ (3 * P)) := by
      have e : Aᶜ = {b | ENNReal.ofReal (√(N + 1 : ℕ) * √g) < residualNorm η r x b} := by
        rw [← Real.sqrt_mul (by positivity)]
        ext b; simp [hA]
      rw [e]
      refine (hres x _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.sq_sqrt (by positivity)]
      have : Real.exp (-(c₁ * (N + 1 : ℕ))) ≤ g ^ (3 * P) := by
        rw [hgL]
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have h8 := mul_le_mul_of_nonneg_left hN1 hc₁.le
        have e2 : c₁ * (3 * P / c₁ * L) = 3 * P * L := by field_simp
        push_cast
        linarith only [h8, e2, hc₁]
      have := mul_le_mul_of_nonneg_left this hC₁.le
      linarith only [this]
    have i2 := lintegral_sq_compl_le (hmeas x) hg (hmom x) hAc h4
    rw [← lintegral_add_compl _ hAm]
    refine (add_le_add i1 i2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : N * g ^ (3 * P) ≤ 1 := le_trans (by gcongr) h3
    linarith only [mul_le_mul_of_nonneg_left this hg.le, mul_le_mul_of_nonneg_right hCst2 hg.le]
  · set T := Cst * √P * L / C₂ - 1 with hT
    have hsP : 1 ≤ √P := Real.one_le_sqrt.2 hP
    have hT1 : Cst * √P * L / (2 * C₂) ≤ T := by
      have : 1 ≤ Cst * √P * L / (2 * C₂) := by
        rw [one_le_div (by positivity)]
        have := mul_le_mul_of_nonneg_left hsP (by positivity : 0 ≤ Cst * L)
        linarith only [this, h5]
      have e : Cst * √P * L / C₂ = 2 * (Cst * √P * L / (2 * C₂)) := by field_simp
      rw [hT, e]; linarith only [this]
    have hT0 : 0 ≤ T := le_trans (by positivity) hT1
    have e : Cst * √(P * g) * L = C₂ * (1 + T) * √g := by
      rw [hT, Real.sqrt_mul (zero_le_one.trans hP)]; field_simp; ring
    rw [e]
    refine (hex x T hT0).trans (ENNReal.ofReal_le_ofReal ?_)
    have a1 : Real.exp (-(c₂ * T ^ 2)) ≤ g ^ (P + 1) := by
      rw [hgL]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have b1 : (Cst * √P * L / (2 * C₂)) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hT1 2
      have b2 : (Cst * √P * L / (2 * C₂)) ^ 2 = Cst ^ 2 * P * L ^ 2 / (4 * C₂ ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hP)]; ring
      have b3 : 2 * P * L ≤ c₂ * (Cst ^ 2 * P * L ^ 2 / (4 * C₂ ^ 2)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have hC : 1 ≤ Cst ^ 2 := one_le_pow₀ hCst
        calc 2 * P * L * (4 * C₂ ^ 2) = P * L * (8 * C₂ ^ 2) := by ring
          _ ≤ P * L * (c₂ * L) := by gcongr
          _ ≤ Cst ^ 2 * (P * L * (c₂ * L)) := le_mul_of_one_le_left (by positivity) hC
          _ = _ := by ring
      have b4 := mul_le_mul_of_nonneg_left (b2 ▸ b1) hc₂.le
      have b5 := mul_le_mul_of_nonneg_right hP (zero_le_one.trans hL)
      linarith only [b3, b4, b5]
    have := mul_le_mul_of_nonneg_left a1 hC₂.le
    linarith only [this, h7]

/-- **Theorem 4.1** from Proposition 4.2, Proposition 4.10, Proposition 4.11, Proposition 4.9 and
the measurability of the norm
of the residual. -/
theorem InductionTheorem.proof_of (hsmall : BC.Small.Stmt) (hres : Residual.NextScale.Stmt)
    (hex : Excess.NextScale.Stmt) (hmom : Density.Moments.Stmt)
    (hmeas : Gauge.NormsMeasurable.Stmt) : InductionTheorem.Stmt := by
  intro μ _ Q hQ
  obtain ⟨C₀, ηs, hC₀, hηs, hsmall⟩ := hsmall μ Q hQ
  obtain ⟨C₁, c₁, P₁, hC₁, hc₁, -, hres⟩ := hres μ Q hQ
  obtain ⟨C₂, c₂, P₂, hC₂, hc₂, -, hex⟩ := hex μ Q hQ
  obtain ⟨B, P₃, hB, hmom⟩ := hmom μ Q hQ 4 (by norm_num)
  set a := √((1 + |Real.log (2 * C₁)|) / c₁) with ha
  set Cst := max C₀ (max (C₁ / c₁ + 4) a) with hCst
  have hC1 : C₀ ≤ Cst := le_max_left _ _
  have hC2 : C₁ / c₁ + 4 ≤ Cst := (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : a ≤ Cst := (le_max_right _ _).trans (le_max_right _ _)
  have hC4 : 1 ≤ Cst := hC₀.trans hC1
  have hC5 : 1 + |Real.log (2 * C₁)| ≤ c₁ * Cst ^ 2 := by
    have : a ^ 2 ≤ Cst ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hC3 2
    rw [ha, Real.sq_sqrt (by positivity), div_le_iff₀ hc₁] at this
    linarith only [this]
  refine ⟨Cst, max 1 (max (B + 2) (max P₁ (max P₂ P₃))), hC4, le_max_left _ _, fun P hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨hP1, hPB, hP₁, hP₂, hP₃⟩ := hP
  obtain ⟨η₁, hη₁, hres⟩ := hres Cst P hC4 hP₁
  obtain ⟨η₂, hη₂, hex⟩ := hex Cst P hC4 hP₂
  obtain ⟨η₃, hη₃, hmom⟩ := hmom Cst P hC4 hP₃
  obtain ⟨η₄, hη₄, hst⟩ := exists_eta_of_eventually
    (eventually_stepSmall (C₁ := C₁) (c₁ := c₁) (C₂ := C₂) hc₂ hP1 hPB hC4) hQ.nondegenerate
  refine ⟨min (min ηs 1) (min η₁ (min η₂ (min η₃ η₄))), by positivity, fun η hη => ?_⟩
  obtain ⟨hη0, hη⟩ := hη
  simp only [le_min_iff] at hη
  obtain ⟨⟨hηs, hη1'⟩, hη1, hη2, hη3, hη4⟩ := hη
  set R₀ := η ^ (-(2 / 5) : ℝ) with hR₀
  have hR₀1 : 1 ≤ R₀ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1' (by norm_num)
  have base : Induction μ Q η Cst P R₀ := hsmall η P Cst hη0 hηs hP1 hC1
  have step : ∀ R, R₀ ≤ R → Induction μ Q η Cst P R → Induction μ Q η Cst P (2 * R) := by
    intro R hR hS r hr
    rcases le_total r R with h | h
    · exact hS r ⟨hr.1, h⟩
    have hr0 : 0 < r := lt_of_lt_of_le one_pos hr.1
    refine inductionAt_of (C₁ := C₁) (c₁ := c₁) (C₂ := C₂) (c₂ := c₂) (B := B)
      (fun x => (hmeas η r hη0.le hr0 x r hr0).2.1) hC₁ hc₁ hC₂ hc₂ hP1 hC4 hC5 hC2
      (hst η ⟨hη0, hη4⟩ r) (hres η ⟨hη0, hη1⟩ R hR hS r ⟨h, hr.2⟩)
      (hex η ⟨hη0, hη2⟩ R hR hS r ⟨h, hr.2⟩) fun x => ?_
    refine le_trans (lintegral_mono fun b => ?_)
      (hmom η ⟨hη0, hη3⟩ R (hR₀1.trans hR) hS r hr x x)
    exact le_add_self
  have all : ∀ n : ℕ, Induction μ Q η Cst P (2 ^ n * R₀) := by
    intro n
    induction n with
    | zero => simpa using base
    | succ n ih =>
      have : (2 : ℝ) ^ (n + 1) * R₀ = 2 * (2 ^ n * R₀) := by ring
      rw [this]
      exact step _
        (le_mul_of_one_le_left (zero_le_one.trans hR₀1) (one_le_pow₀ (by norm_num))) ih
  intro R _
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (one_lt_two : (1 : ℝ) < 2)
  exact (all n).mono (hn.le.trans (le_mul_of_one_le_right (by positivity) hR₀1))

end PlanarDrift
