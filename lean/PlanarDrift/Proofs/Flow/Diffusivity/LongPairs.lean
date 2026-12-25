module

public import PlanarDrift.Proofs.Flow.Diffusivity.Paired

/-! For `Flow.FourSecond.Stmt`: the pairings `ABAB` and `ABBA`, §7.6. Three long bonds, or
two long bonds with the last point close to the first one, give the sums of `(1+|x|) ϖ(x)³` and of
`ϖ(x)²`, which are logarithmic. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open PlanarDrift.FlowBonds (mul_weight_succ weight_le_one)
open PlanarDrift.FlowSeries (latticePoint_add weight_neg)

namespace PlanarDrift.FlowDiff

/-- The points of `ABAB`: `(x, a, x + e)` for `a` and `e` close to `0`. -/
@[expose] def ababE : (Fin 3 → Fin 2 → ℤ) ≃ (Fin 3 → Fin 2 → ℤ) where
  toFun p := ![p 0, p 1, p 2 - p 0]
  invFun q := ![q 0, q 1, q 0 + q 2]
  left_inv p := by funext j; fin_cases j <;> simp
  right_inv q := by funext j; fin_cases j <;> simp

/-- The points of `ABBA`: `(x, x + e, a)` for `a` and `e` close to `0`. -/
@[expose] def abbaE : (Fin 3 → Fin 2 → ℤ) ≃ (Fin 3 → Fin 2 → ℤ) where
  toFun p := ![p 0, p 2, p 1 - p 0]
  invFun q := ![q 0, q 0 + q 2, q 1]
  left_inv p := by funext j; fin_cases j <;> simp
  right_inv q := by funext j; fin_cases j <;> simp

/-- The sum over a long bond, with the exponent two, and two close points. -/
theorem exists_long_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ℓ : ℕ) (M : ℝ), 1 ≤ ℓ → 1 ≤ M →
    ∀ e : (Fin 3 → Fin 2 → ℤ) ≃ (Fin 3 → Fin 2 → ℤ), ∃ S : ℝ,
      HasSum (fun p => Bg.weight 2 (1 / 10) M (e p 0) * near ℓ (e p 1) * near ℓ (e p 2)) S ∧
        S ≤ C * (ℓ : ℝ) ^ 4 * Real.log (2 * M) := by
  obtain ⟨C, hC0, hC⟩ := exists_sum_near
  obtain ⟨C', hC'⟩ := Bg.LatticeSum.proof (1 / 10) (by norm_num)
  refine ⟨|C'| * C ^ 2, by positivity, fun ℓ M hℓ hM e => ?_⟩
  obtain ⟨s1, s2⟩ := hC ℓ hℓ
  obtain ⟨t1, t2⟩ := hC' M 2 hM
  have hlog : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
  have h1 := hasSum_prod_fin (m := 3) (f := ![Bg.weight 2 (1 / 10) M, near ℓ, near ℓ])
    (S := ![∑' x, Bg.weight 2 (1 / 10) M x, ∑' x, near ℓ x, ∑' x, near ℓ x])
    (fun j x => by fin_cases j; exacts [weight_nonneg' _ _ _ _, near_nonneg _ _, near_nonneg _ _])
    fun j => by fin_cases j; exacts [t1.hasSum, s1.hasSum, s1.hasSum]
  have h2 := e.hasSum_iff.2 h1
  simp only [Fin.prod_univ_three] at h2
  refine ⟨_, h2, ?_⟩
  change (∑' x, Bg.weight 2 (1 / 10) M x) * (∑' x, near ℓ x) * (∑' x, near ℓ x) ≤ _
  have h3 : ∑' x, Bg.weight 2 (1 / 10) M x ≤ |C'| * Real.log (2 * M) :=
    t2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hlog)
  have h4 : 0 ≤ ∑' x, near ℓ x := tsum_nonneg (near_nonneg ℓ)
  calc _ ≤ |C'| * Real.log (2 * M) * (C * (ℓ : ℝ) ^ 2) * (C * (ℓ : ℝ) ^ 2) := by gcongr
    _ = _ := by ring

section

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}
  {G K : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}

theorem abab_le (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T) (p : Fin 3 → Fin 2 → ℤ) :
    |secondMoment K Rm T (meanPaired μ D Rm ![false, true, false, true] p) (p 2)| ≤
      20000 * G ^ 8 * (2 * A) ^ 4 * (Bg.weight 2 (1 / 10) (K + ℓ) (ababE p 0) * near ℓ (ababE p 1) *
        near ℓ (ababE p 2)) := by
  have hG := h.one_le
  have hG0 : 0 ≤ G := by linarith
  have hA := hc.two_nonneg
  have hℓ1 := h.one_le_side
  have hℓ : 1 ≤ ℓ := by exact_mod_cast hℓ1
  have hM : (ℓ : ℝ) ≤ K + ℓ := by linarith [h.length]
  have hw0 := weight_nonneg' 2 (1 / 10) (K + ℓ) (p 0)
  change _ ≤ 20000 * G ^ 8 * (2 * A) ^ 4 * (Bg.weight 2 (1 / 10) (K + ℓ) (p 0) * near ℓ (p 1) *
    near ℓ (p 2 - p 0))
  by_cases hp : ‖p 1‖ ≤ ℓ ∧ ‖p 2 - p 0‖ ≤ ℓ
  · rw [near_eq_one hp.1, near_eq_one hp.2, mul_one, mul_one]
    refine (abs_paired_le hc h _ p).trans ?_
    rw [bondProd_three, zero_sub, weight_neg]
    set w := Bg.weight 1 (1 / 10) (K + ℓ) (p 0) with hw
    have w0 : 0 ≤ w := weight_nonneg' _ _ _ _
    have h1 : Bg.weight 1 (1 / 10) (K + ℓ) (p 0 - p 1) ≤ 27 * ℓ * w := by
      refine weight_shift_le hℓ hM ?_
      rw [show p 0 - p 1 - p 0 = -p 1 by abel, norm_neg]
      linarith [hp.1]
    have h2 : Bg.weight 1 (1 / 10) (K + ℓ) (p 1 - p 2) ≤ 27 * ℓ * w := by
      rw [hw, ← weight_neg _ _ _ (p 0)]
      refine weight_shift_le hℓ hM ?_
      rw [show p 1 - p 2 - -p 0 = p 1 - (p 2 - p 0) by abel]
      linarith [norm_sub_le (p 1) (p 2 - p 0), hp.1, hp.2]
    have h3 : 1 + ‖latticePoint (p 2)‖ ≤ 3 * ℓ * (1 + ‖latticePoint (p 0)‖) := by
      have a1 := norm_add_le (latticePoint (p 0)) (latticePoint (p 2 - p 0))
      rw [← latticePoint_add, add_sub_cancel] at a1
      have a2 := norm_lattice_le (p 2 - p 0)
      nlinarith [norm_nonneg (latticePoint (p 0)), hp.2]
    have h4 : (1 + ‖latticePoint (p 0)‖) * (w * (w * w)) ≤ Bg.weight 2 (1 / 10) (K + ℓ) (p 0) := by
      have hM0 : 0 < K + ℓ := by linarith
      rw [← mul_weight_succ 2]
      gcongr
      exact (mul_le_mul_of_nonneg_left (mul_weight_add 1 1 _ _ (by norm_num) hM0 _) w0).trans
        (mul_weight_add 1 2 _ _ (by norm_num) hM0 _)
    have e1 := weight_nonneg' 1 (1 / 10) (K + ℓ) (p 0 - p 1)
    have e2 := weight_nonneg' 1 (1 / 10) (K + ℓ) (p 1 - p 2)
    calc _ ≤ 9 * G ^ 2 * ((2 * A) ^ 4 * G ^ 3) * ((3 * ℓ * (1 + ‖latticePoint (p 0)‖)) *
          (w * (27 * ℓ * w) * (27 * ℓ * w))) := by gcongr
      _ = 19683 * (G ^ 5 * (2 * A) ^ 4 * (ℓ : ℝ) ^ 3) *
          ((1 + ‖latticePoint (p 0)‖) * (w * (w * w))) := by ring
      _ ≤ 20000 * (G ^ 5 * (2 * A) ^ 4 * G ^ 3) * Bg.weight 2 (1 / 10) (K + ℓ) (p 0) := by
          gcongr
          · norm_num
          · exact h.side
      _ = _ := by ring
  · obtain ⟨Φ, hΦ⟩ := h.exists_second (p 2)
    rw [meanPaired_abab hc h hp, ← hΦ, map_zero, abs_zero]
    have := near_nonneg ℓ (p 1)
    have := near_nonneg ℓ (p 2 - p 0)
    positivity

theorem abba_le (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T) (p : Fin 3 → Fin 2 → ℤ) :
    |secondMoment K Rm T (meanPaired μ D Rm ![false, true, true, false] p) (p 2)| ≤
      20000 * G ^ 8 * (2 * A) ^ 4 * (Bg.weight 2 (1 / 10) (K + ℓ) (abbaE p 0) * near ℓ (abbaE p 1) *
        near ℓ (abbaE p 2)) := by
  have hG := h.one_le
  have hG0 : 0 ≤ G := by linarith
  have hA := hc.two_nonneg
  have hℓ1 := h.one_le_side
  have hℓ : 1 ≤ ℓ := by exact_mod_cast hℓ1
  have hM : (ℓ : ℝ) ≤ K + ℓ := by linarith [h.length]
  have hM0 : 0 < K + ℓ := by linarith
  have hw0 := weight_nonneg' 2 (1 / 10) (K + ℓ) (p 0)
  change _ ≤ 20000 * G ^ 8 * (2 * A) ^ 4 * (Bg.weight 2 (1 / 10) (K + ℓ) (p 0) * near ℓ (p 2) *
    near ℓ (p 1 - p 0))
  by_cases hp : ‖p 2‖ ≤ ℓ ∧ ‖p 1 - p 0‖ ≤ ℓ
  · rw [near_eq_one hp.1, near_eq_one hp.2, mul_one, mul_one]
    refine (abs_paired_le hc h _ p).trans ?_
    rw [bondProd_three, zero_sub, weight_neg]
    set w := Bg.weight 1 (1 / 10) (K + ℓ) (p 0) with hw
    have w0 : 0 ≤ w := weight_nonneg' _ _ _ _
    have h1 : Bg.weight 1 (1 / 10) (K + ℓ) (p 0 - p 1) ≤ 1 :=
      weight_le_one (a := 1) (by norm_num) hM0 _
    have h2 : Bg.weight 1 (1 / 10) (K + ℓ) (p 1 - p 2) ≤ 27 * ℓ * w := by
      refine weight_shift_le hℓ hM ?_
      rw [show p 1 - p 2 - p 0 = (p 1 - p 0) - p 2 by abel]
      linarith [norm_sub_le (p 1 - p 0) (p 2), hp.1, hp.2]
    have h3 : 1 + ‖latticePoint (p 2)‖ ≤ 3 * ℓ := by
      linarith [norm_lattice_le (p 2), hp.1]
    have h4 : w * w ≤ Bg.weight 2 (1 / 10) (K + ℓ) (p 0) :=
      mul_weight_add 1 1 _ _ (by norm_num) hM0 _
    have e1 := weight_nonneg' 1 (1 / 10) (K + ℓ) (p 0 - p 1)
    have e2 := weight_nonneg' 1 (1 / 10) (K + ℓ) (p 1 - p 2)
    have hℓ2 : (ℓ : ℝ) ^ 2 ≤ G ^ 3 := by
      calc (ℓ : ℝ) ^ 2 ≤ G ^ 2 := by gcongr; exact h.side
        _ ≤ G ^ 3 := pow_le_pow_right₀ hG (by norm_num)
    calc _ ≤ 9 * G ^ 2 * ((2 * A) ^ 4 * G ^ 3) * ((3 * ℓ) * (w * 1 * (27 * ℓ * w))) := by gcongr
      _ = 729 * (G ^ 5 * (2 * A) ^ 4 * (ℓ : ℝ) ^ 2) * (w * w) := by ring
      _ ≤ 20000 * (G ^ 5 * (2 * A) ^ 4 * G ^ 3) * Bg.weight 2 (1 / 10) (K + ℓ) (p 0) := by
          gcongr
          norm_num
      _ = _ := by ring
  · obtain ⟨Φ, hΦ⟩ := h.exists_second (p 2)
    rw [meanPaired_abba hc h hp, ← hΦ, map_zero, abs_zero]
    have := near_nonneg ℓ (p 2)
    have := near_nonneg ℓ (p 1 - p 0)
    positivity

theorem diffusivityPairing_eq (hc : Cor μ ℓ A D) (h : Level G K ℓ Rm (∫ d, D d ∂μ))
    (c : Fin 4 → Bool) : diffusivityPairing μ K Rm D c =
      ∑' p : Fin 3 → Fin 2 → ℤ, secondMoment K Rm (∫ d, D d ∂μ) (meanPaired μ D Rm c p) (p 2) :=
  tsum_congr fun p => integral_second_paired hc h c p _

end

/-- §7.6: the pairings `ABAB` and `ABBA`. -/
theorem exists_long_pairs : ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure Drift} [IsProbabilityMeasure μ]
    {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ} {G K : ℝ}
    {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}, Cor μ ℓ A D →
    Level G K ℓ Rm (∫ d, D d ∂μ) →
      |diffusivityPairing μ K Rm D ![false, true, false, true]| ≤
        C * G ^ 12 * (2 * A) ^ 4 * Real.log (2 * (K + ℓ)) ∧
      |diffusivityPairing μ K Rm D ![false, true, true, false]| ≤
        C * G ^ 12 * (2 * A) ^ 4 * Real.log (2 * (K + ℓ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_long_sum
  refine ⟨20000 * C, by positivity, fun {μ _ ℓ A D G K Rm} hc h => ?_⟩
  have hG := h.one_le
  have hG0 : 0 ≤ G := by linarith
  have hA := hc.two_nonneg
  have hℓ1 := h.one_le_side
  have hM : 1 ≤ K + ℓ := by linarith [h.length]
  have hlog : 0 ≤ Real.log (2 * (K + ℓ)) := Real.log_nonneg (by linarith)
  have key {f : (Fin 3 → Fin 2 → ℤ) → ℝ} (e : (Fin 3 → Fin 2 → ℤ) ≃ (Fin 3 → Fin 2 → ℤ))
      (hf : ∀ p, |f p| ≤ 20000 * G ^ 8 * (2 * A) ^ 4 * (Bg.weight 2 (1 / 10) (K + ℓ) (e p 0) *
        near ℓ (e p 1) * near ℓ (e p 2))) :
      |∑' p, f p| ≤ 20000 * C * G ^ 12 * (2 * A) ^ 4 * Real.log (2 * (K + ℓ)) := by
    obtain ⟨S, h1, h2⟩ := hC ℓ (K + ℓ) (by exact_mod_cast hℓ1) hM e
    have h3 := h1.mul_left (20000 * G ^ 8 * (2 * A) ^ 4)
    have h4 := (abs_tsum_le h3.summable hf).2
    rw [h3.tsum_eq] at h4
    refine h4.trans ?_
    calc _ ≤ 20000 * G ^ 8 * (2 * A) ^ 4 * (C * G ^ 4 * Real.log (2 * (K + ℓ))) := by
          gcongr
          refine h2.trans ?_
          gcongr
          exact h.side
      _ = _ := by ring
  rw [diffusivityPairing_eq hc h, diffusivityPairing_eq hc h]
  exact ⟨key ababE (abab_le hc h), key abbaE (abba_le hc h)⟩

end PlanarDrift.FlowDiff
