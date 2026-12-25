module

public import PlanarDrift.Proofs.Flow.MeanShort.PairFree

/-! The expansion of the second order of the free bonds, for a source with integral zero
(`docs/mean-resolvent.md`, second part, second and fourth row of the table). -/

public section

open MeasureTheory Set
open scoped Gradient

namespace PlanarDrift.FlowMeanShort

open FlowBonds FlowMeanDot

/-- The bounds of the second order at one length `K`; the constant is `D`, and `s = 1/(1+|z|)`. -/
structure SecondOne (D σ K : ℝ) (ℓ : ℕ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (q : SourceSpace) : Prop where
  third : ∀ z, 4 * (ℓ : ℝ) < ‖latticePoint z‖ →
    (R z q - lin ℓ (sect σ K ℓ z q)).osc ≤ D * (ℓ : ℝ) ^ 3 * (size z)⁻¹ ^ 3 * ‖q‖
  sec : ∀ z j, |sect σ K ℓ z q j| ≤ D * (size z)⁻¹ ^ 2 * ‖q‖
  shift : ∀ x y : Fin 2 → ℤ, ‖x‖ ≤ ℓ → ∀ j,
    |sect σ K ℓ (x - y) q j - sect σ K ℓ (-y) q j| ≤
      D * (ℓ : ℝ) ^ 3 * (size y)⁻¹ ^ 3 * ‖q‖

/-- The bounds of the second order for the difference between two lengths. -/
structure SecondTwo (D σ K K' : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (q : SourceSpace) : Prop where
  third : ∀ z, 4 * (ℓ : ℝ) < ‖latticePoint z‖ →
    (R' z q - R z q - lin ℓ (fun j => sect σ K' ℓ z q j - sect σ K ℓ z q j)).osc ≤
      D * (ℓ : ℝ) ^ 3 * ((1 + Real.log K') * (K ^ 2)⁻¹) * (size z)⁻¹ * ‖q‖
  sec : ∀ z j, |sect σ K' ℓ z q j - sect σ K ℓ z q j| ≤
    D * ((1 + Real.log K') * (K ^ 2)⁻¹) * ‖q‖
  shift : ∀ x y : Fin 2 → ℤ, ‖x‖ ≤ ℓ → ∀ j,
    |(sect σ K' ℓ (x - y) q j - sect σ K ℓ (x - y) q j) -
      (sect σ K' ℓ (-y) q j - sect σ K ℓ (-y) q j)| ≤
      D * (ℓ : ℝ) ^ 3 * ((1 + Real.log K') * (K ^ 2)⁻¹) * (size y)⁻¹ * ‖q‖

theorem sect_even {σ K : ℝ} {ℓ : ℕ} {q : SourceSpace} (hq : q.IsOdd) (z : Fin 2 → ℤ)
    (j : Fin 2) : sect σ K ℓ (-z) q j = sect σ K ℓ z q j := by
  unfold sect
  by_cases h : 4 * (ℓ : ℝ) < ‖latticePoint z‖
  · rw [far_pos h, far_pos (by rwa [latticePoint_neg, norm_neg]), latticePoint_neg, sec_neg hq]
  · rw [far_neg h, far_neg (by rwa [latticePoint_neg, norm_neg])]

private theorem coef_sub {σ K K' : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K) (hKK : K ≤ K') :
    |(1 - (K' ^ 2)⁻¹) * σ⁻¹ - (1 - (K ^ 2)⁻¹) * σ⁻¹| ≤ 2 * (K ^ 2)⁻¹ := by
  have h0 : 0 < σ := by linarith [hσ.1]
  have h1 : σ⁻¹ ≤ 2 := by rw [inv_le_comm₀ h0 two_pos]; linarith [hσ.1]
  rw [← sub_mul, abs_mul, abs_of_pos (inv_pos.2 h0), mul_comm]
  exact mul_le_mul h1 (FlowMeanDot.gamma_sub hK hKK) (abs_nonneg _) two_pos.le

private theorem fn_far {σ K : ℝ} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} (hR : IsFreeBond σ K ℓ R)
    {z : Fin 2 → ℤ} (hz : 4 * (ℓ : ℝ) < ‖latticePoint z‖) (q : SourceSpace) :
    ∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) → (R z q).fn y =
      (1 - (K ^ 2)⁻¹) * σ⁻¹ * yconv (mass σ K) q.fn (latticePoint z) y := by
  filter_upwards [free_fn hR z q] with y h hy
  rw [h hy, translate_zero hℓ hz q hy, zero_add]

theorem exists_second (hB : Flow.SpaceBasic.Stmt) : ∃ D : ℝ, 1 ≤ D ∧
    ∀ (σ K K' : ℝ) (ℓ : ℕ) (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
      (q : SourceSpace), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → 3 ≤ ℓ → IsFreeBond σ K ℓ R →
      IsFreeBond σ K' ℓ R' → q.integral = 0 →
      SecondOne D σ K ℓ R q ∧ SecondTwo D σ K K' ℓ R R' q := by
  obtain ⟨C, hC, hf⟩ := exists_fieldBound
  obtain ⟨c, hc, ho⟩ := exists_osc_le
  have hcC : 0 ≤ c * C := mul_nonneg hc.le (by linarith only [hC])
  have hCD : 126 * C ≤ 5000 * C + 14 * c * C := by linarith only [hC, hcC]
  have h14 : 14 * C ≤ 5000 * C + 14 * c * C := by linarith only [hC, hcC]
  refine ⟨5000 * C + 14 * c * C, by linarith only [hC, hcC],
    fun σ K K' ℓ R R' q hσ hK hKK hℓ hR hR' hq => ?_⟩
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ3 : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  obtain ⟨he0, he2⟩ := coef_mem hσ hK
  have hee := coef_sub hσ hK hKK
  have hl : 0 ≤ Real.log K' := Real.log_nonneg (hK.trans hKK)
  set e := (1 - (K ^ 2)⁻¹) * σ⁻¹ with he
  set e' := (1 - (K' ^ 2)⁻¹) * σ⁻¹ with he'
  set L := (1 + Real.log K') * (K ^ 2)⁻¹ with hL
  have hL0 : 0 ≤ L := by positivity
  have hn := norm_nonneg q
  have field := fun a ha => hf σ K K' e e' ℓ a hσ hK hKK hℓ ha he0 he2 hee
  have comp : ∀ (v : Plane) j, |v j| ≤ ‖v‖ := fun v j => PiLp.norm_apply_le v j
  have sd : ∀ z j, sect σ K' ℓ z q j - sect σ K ℓ z q j = far ℓ (fun p =>
      (e' • sec (mass σ K') q p + (-e) • sec (mass σ K) q p) j) z := fun z j => by
    rw [sect, sect, far_sub]
    congr 1; ext p
    simp [he, he', sub_eq_add_neg]
  have pos : ∀ a : Plane, 0 ≤ (1 + ‖a‖)⁻¹ ∧ (1 + ‖a‖)⁻¹ ≤ 1 := fun a =>
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [norm_nonneg a])⟩
  constructor
  · have b1 : ∀ a : Plane, 4 * (ℓ : ℝ) < ‖a‖ → ∀ j, |(e • sec (mass σ K) q a) j| ≤
        14 * (C * (1 + ‖a‖)⁻¹ ^ 2) * ‖q‖ := fun a ha j => by
      have h1 := (field a ha).1.sec_le hq
      rw [zero_smul, add_zero] at h1
      exact (comp _ j).trans h1
    have b2 : ∀ a k : Plane, 4 * (ℓ : ℝ) < ‖a‖ → ‖k‖ ≤ 2 * ℓ → ∀ j,
        |(e • sec (mass σ K) q (a + k)) j - (e • sec (mass σ K) q a) j| ≤
          28 * C * ℓ * ‖q‖ * (1 + ‖a‖)⁻¹ ^ 3 := fun a k ha hk j => by
      have h1 := (field a ha).1.sec_sub_le hq hk
      simp only [zero_smul, add_zero] at h1
      have := (pos a).1
      refine (comp (e • sec (mass σ K) q (a + k) - e • sec (mass σ K) q a) j).trans (h1.trans ?_)
      calc _ ≤ 14 * (C * (1 + ‖a‖)⁻¹ ^ 3) * (2 * ℓ) * ‖q‖ := by gcongr
        _ = _ := by ring
    refine ⟨fun z hz => ?_, fun z j => ?_, fun x y hx j => ?_⟩
    · have h1 := (field _ hz).1.osc_le (u := q) (w := R z q) hc ho hB hq (by
        filter_upwards [fn_far hℓ hR hz q] with y hy hy'
        rw [hy hy', zero_mul, add_zero])
      rw [zero_smul, add_zero] at h1
      have e1 : lin ℓ (sect σ K ℓ z q) =
          ∑ j, (e • sec (mass σ K) q (latticePoint z)) j • LocalSpace.coord ℓ j := by
        simp only [lin, sect, far_pos hz, he]
      rw [e1]
      refine h1.trans ?_
      have h2 : 0 ≤ (ℓ : ℝ) ^ 3 * (size z)⁻¹ ^ 3 * ‖q‖ := by
        have := (inv_size z).1.le
        positivity
      calc _ = 14 * c * C * ((ℓ : ℝ) ^ 3 * (size z)⁻¹ ^ 3 * ‖q‖) := by unfold size; ring
        _ ≤ (5000 * C + 14 * c * C) * ((ℓ : ℝ) ^ 3 * (size z)⁻¹ ^ 3 * ‖q‖) :=
          mul_le_mul_of_nonneg_right (by linarith only [hC]) h2
        _ = _ := by ring
    · have h2 := (inv_size z).1.le
      have h3 : 0 ≤ (size z)⁻¹ ^ 2 * ‖q‖ := by positivity
      by_cases hz : 4 * (ℓ : ℝ) < ‖latticePoint z‖
      · rw [sect, far_pos hz]
        refine (b1 _ hz j).trans ?_
        calc _ = 14 * C * ((size z)⁻¹ ^ 2 * ‖q‖) := by unfold size; ring
          _ ≤ (5000 * C + 14 * c * C) * ((size z)⁻¹ ^ 2 * ‖q‖) :=
            mul_le_mul_of_nonneg_right h14 h3
          _ = _ := by ring
      · rw [sect, far_neg hz, abs_zero]; positivity
    · refine (far_shift hℓ (P := 14 * C * ‖q‖) (S := 28 * C * ℓ * ‖q‖) (n := 3) (by positivity)
        (by positivity) (fun a ha _ => (b1 a ha j).trans ?_) (fun a k ha hk => b2 a k ha hk j)
        hx y).trans ?_
      · have := pow_le_one₀ (n := 2) (pos a).1 (pos a).2
        calc _ ≤ 14 * (C * 1) * ‖q‖ := by gcongr
          _ = _ := by ring
      · have h2 := (inv_size y).1.le
        calc _ = (28 * C * ℓ + 4802 * C * (ℓ : ℝ) ^ 3) * ((size y)⁻¹ ^ 3 * ‖q‖) := by ring
          _ ≤ (28 * C * (ℓ : ℝ) ^ 3 + 4802 * C * (ℓ : ℝ) ^ 3) * ((size y)⁻¹ ^ 3 * ‖q‖) := by gcongr
          _ = (4830 * C) * ((ℓ : ℝ) ^ 3 * ((size y)⁻¹ ^ 3 * ‖q‖)) := by ring
          _ ≤ (5000 * C + 14 * c * C) * ((ℓ : ℝ) ^ 3 * ((size y)⁻¹ ^ 3 * ‖q‖)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC, hcC]) (by positivity)
          _ = _ := by ring
  · have b1 : ∀ a : Plane, 4 * (ℓ : ℝ) < ‖a‖ → ∀ j,
        |(e' • sec (mass σ K') q a + (-e) • sec (mass σ K) q a) j| ≤ 14 * C * L * ‖q‖ :=
      fun a ha j => ((comp _ j).trans ((field a ha).2.sec_le hq)).trans_eq (by rw [hL]; ring)
    have b2 : ∀ a k : Plane, 4 * (ℓ : ℝ) < ‖a‖ → ‖k‖ ≤ 2 * ℓ → ∀ j,
        |(e' • sec (mass σ K') q (a + k) + (-e) • sec (mass σ K) q (a + k)) j -
          (e' • sec (mass σ K') q a + (-e) • sec (mass σ K) q a) j| ≤
          28 * C * L * ℓ * ‖q‖ * (1 + ‖a‖)⁻¹ ^ 1 := fun a k ha hk j => by
      have h1 := (field a ha).2.sec_sub_le hq hk
      have := (pos a).1
      refine (comp ((e' • sec (mass σ K') q (a + k) + (-e) • sec (mass σ K) q (a + k)) -
        (e' • sec (mass σ K') q a + (-e) • sec (mass σ K) q a)) j).trans (h1.trans ?_)
      calc _ ≤ 14 * (C * (1 + Real.log K') * (K ^ 2)⁻¹ * (1 + ‖a‖)⁻¹) * (2 * ℓ) * ‖q‖ := by gcongr
        _ = _ := by rw [hL]; ring
    refine ⟨fun z hz => ?_, fun z j => ?_, fun x y hx j => ?_⟩
    · have h1 := (field _ hz).2.osc_le (u := q) (w := R' z q - R z q) hc ho hB hq (by
        filter_upwards [fn_far hℓ hR hz q, fn_far hℓ hR' hz q, datum_fn_sub (R' z q) (R z q)]
          with y h1 h2 h3 hy'
        rw [h3, h1 hy', h2 hy']; ring)
      have e1 : lin ℓ (fun j => sect σ K' ℓ z q j - sect σ K ℓ z q j) =
          ∑ j, (e' • sec (mass σ K') q (latticePoint z) +
            (-e) • sec (mass σ K) q (latticePoint z)) j • LocalSpace.coord ℓ j := by
        simp only [lin, sd, far_pos hz]
      rw [e1]
      refine h1.trans ?_
      have h2 : 0 ≤ (ℓ : ℝ) ^ 3 * L * (size z)⁻¹ * ‖q‖ := by
        have := (inv_size z).1.le
        positivity
      calc _ = 14 * c * C * ((ℓ : ℝ) ^ 3 * L * (size z)⁻¹ * ‖q‖) := by rw [hL]; unfold size; ring
        _ ≤ (5000 * C + 14 * c * C) * ((ℓ : ℝ) ^ 3 * L * (size z)⁻¹ * ‖q‖) :=
          mul_le_mul_of_nonneg_right (by linarith) h2
        _ = _ := by ring
    · rw [sd]
      have h3 : 0 ≤ L * ‖q‖ := by positivity
      by_cases hz : 4 * (ℓ : ℝ) < ‖latticePoint z‖
      · rw [far_pos hz]
        refine (b1 _ hz j).trans ?_
        calc _ = 14 * C * (L * ‖q‖) := by ring
          _ ≤ (5000 * C + 14 * c * C) * (L * ‖q‖) := mul_le_mul_of_nonneg_right h14 h3
          _ = _ := by ring
      · rw [far_neg hz, abs_zero]; positivity
    · rw [sd, sd]
      refine (far_shift hℓ (P := 14 * C * L * ‖q‖) (S := 28 * C * L * ℓ * ‖q‖) (n := 1)
        (by positivity) (by positivity) (fun a ha _ => b1 a ha j)
        (fun a k ha hk => b2 a k ha hk j) hx y).trans ?_
      have h2 := (inv_size y).1.le
      calc _ = 126 * C * (ℓ * (L * (size y)⁻¹ * ‖q‖)) := by ring
        _ ≤ (5000 * C + 14 * c * C) * ((ℓ : ℝ) ^ 3 * (L * (size y)⁻¹ * ‖q‖)) := by
          gcongr
        _ = _ := by ring

end PlanarDrift.FlowMeanShort
