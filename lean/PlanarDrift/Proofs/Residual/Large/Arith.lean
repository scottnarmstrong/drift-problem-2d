module

public import PlanarDrift.Defs.Residual

/-! The bookkeeping of Step 5 of Lemma 11.10, §11.5. -/

public section

namespace PlanarDrift.ResLarge

/-- A sum with at most `nB` bad terms. -/
lemma abs_sum_le {ι : Type*} (F : Finset ι) (good : ι → Prop) (f : ι → ℝ) {G B nF nB : ℝ}
    (hG : 0 ≤ G) (hB : 0 ≤ B) (hgood : ∀ i ∈ F, good i → |f i| ≤ G)
    (hbad : ∀ i ∈ F, ¬good i → |f i| ≤ B) (hF : (F.card : ℝ) ≤ nF)
    (hFb : (({i | i ∈ F ∧ ¬good i} : Set ι).ncard : ℝ) ≤ nB) :
    |∑ i ∈ F, f i| ≤ nF * G + nB * B := by
  classical
  have h1 : ∀ i ∈ F, |f i| ≤ G + if ¬good i then B else 0 := fun i hi => by
    split
    · exact (hbad i hi ‹_›).trans (le_add_of_nonneg_left hG)
    · rw [add_zero]; exact hgood i hi (not_not.1 ‹_›)
  have h0 : ((F.filter fun i => ¬good i).card : ℝ) ≤ nB := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]; exact hFb
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hF hG) (mul_le_mul_of_nonneg_right h0 hB)

/-- The good squares: `δ (D + δ)` and the probability that a completion is not good. Here
`q = g^{1/10}`. -/
lemma good_arith {q a E Y C δ D v Ψ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (ha : 0 ≤ a) (hE : 1 ≤ E)
    (hY : 1 ≤ Y) (hC : 0 ≤ C) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Y * q ^ 5) (hD0 : 0 ≤ D)
    (hD : D ≤ Y * (2 * E) * (a + q ^ 10)) (hv : v ≤ 4 * q ^ 20)
    (hΨ0 : 0 ≤ Ψ) (hΨ : Ψ ≤ Y * δ * (1 + a) * (2 * E)) :
    C * δ * (D + δ) + v * Ψ ≤ (3 * C + 8) * (E * Y ^ 2) * (q ^ 5 * (a + q ^ 5)) := by
  have hY0 : 0 ≤ Y := by linarith
  have hE0 : 0 ≤ E := by linarith
  have q5 : 0 ≤ q ^ 5 := by positivity
  have q10 : q ^ 10 ≤ q ^ 5 := pow_le_pow_of_le_one hq.le hq1 (by norm_num)
  have q20 : q ^ 20 ≤ q ^ 5 := pow_le_pow_of_le_one hq.le hq1 (by norm_num)
  have q20' : q ^ 20 ≤ 1 := pow_le_one₀ hq.le hq1
  have h1 : D + δ ≤ 3 * (Y * E) * (a + q ^ 5) := by
    have e1 : Y * (2 * E) * (a + q ^ 10) ≤ Y * (2 * E) * (a + q ^ 5) := by gcongr
    have e2 : Y * q ^ 5 ≤ Y * E * (a + q ^ 5) := by
      calc Y * q ^ 5 = Y * 1 * (0 + q ^ 5) := by ring
        _ ≤ _ := by gcongr
    linarith
  have h2 : C * δ * (D + δ) ≤ C * (Y * q ^ 5) * (3 * (Y * E) * (a + q ^ 5)) := by gcongr
  have h3 : v * Ψ ≤ 4 * q ^ 20 * (Y * (Y * q ^ 5) * (1 + a) * (2 * E)) := by
    have : Ψ ≤ Y * (Y * q ^ 5) * (1 + a) * (2 * E) := hΨ.trans (by gcongr)
    gcongr
  have h4 : q ^ 20 * (1 + a) ≤ a + q ^ 5 := by nlinarith
  have h5 : 4 * q ^ 20 * (Y * (Y * q ^ 5) * (1 + a) * (2 * E)) ≤
      8 * (E * Y ^ 2 * q ^ 5) * (a + q ^ 5) := by
    calc _ = 8 * (E * Y ^ 2 * q ^ 5) * (q ^ 20 * (1 + a)) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ C * (Y * q ^ 5) * (3 * (Y * E) * (a + q ^ 5)) +
        8 * (E * Y ^ 2 * q ^ 5) * (a + q ^ 5) := add_le_add h2 (h3.trans h5)
    _ = _ := by ring

/-- (11.17): the sum of the good squares and the `M` bad ones. -/
lemma total_arith {q a E Y C CL δ h c M X : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (ha : 0 ≤ a)
    (hE : 1 ≤ E) (hY : 1 ≤ Y) (hC : 0 ≤ C) (hCL : 0 ≤ CL) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Y * q ^ 5)
    (hh1 : q / 2 ≤ h) (hh2 : h ≤ q) (hc : 0 ≤ c) (hM : M ≤ Y)
    (hX : X ≤ (3 * C + 8) * (E * Y ^ 2) * (q ^ 5 * (a + q ^ 5))) :
    121 / h ^ 2 * (c * (h * X)) + M * (c * (16 * a * h * E + h * (CL * δ))) ≤
      c * (242 * (3 * C + 8) + 16 + CL) * Y ^ 2 * (q ^ 6 + q * a) * E := by
  have hh0 : 0 < h := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have h1 : 1 / h ≤ 2 / q := by
    rw [div_le_div_iff₀ hh0 hq]; linarith
  have q4 : q ^ 4 ≤ q := by
    simpa using pow_le_pow_of_le_one hq.le hq1 (by norm_num : 1 ≤ 4)
  have q9 : q ^ 9 ≤ q ^ 6 := pow_le_pow_of_le_one hq.le hq1 (by norm_num)
  have g1 : 121 / h ^ 2 * (c * (h * X)) ≤
      c * (242 * (3 * C + 8)) * Y ^ 2 * (q ^ 6 + q * a) * E := by
    calc 121 / h ^ 2 * (c * (h * X)) = 121 * c * X * (1 / h) := by field_simp
      _ ≤ 121 * c * ((3 * C + 8) * (E * Y ^ 2) * (q ^ 5 * (a + q ^ 5))) * (2 / q) := by gcongr
      _ = c * (242 * (3 * C + 8)) * Y ^ 2 * (q ^ 9 + q ^ 4 * a) * E := by field_simp; ring
      _ ≤ _ := by gcongr
  have g2 : M * (c * (16 * a * h * E + h * (CL * δ))) ≤
      c * (16 + CL) * Y ^ 2 * (q ^ 6 + q * a) * E := by
    have e1 : 16 * a * h * E ≤ 16 * (Y * (q * a) * E) := by
      calc 16 * a * h * E ≤ 16 * a * q * E := by gcongr
        _ = 16 * (1 * (q * a) * E) := by ring
        _ ≤ _ := by gcongr
    have e2 : h * (CL * δ) ≤ CL * (Y * q ^ 6 * E) := by
      calc h * (CL * δ) ≤ q * (CL * (Y * q ^ 5)) := by gcongr
        _ = CL * (Y * q ^ 6 * 1) := by ring
        _ ≤ _ := by gcongr
    have e3 : 16 * a * h * E + h * (CL * δ) ≤ (16 + CL) * (Y * (q ^ 6 + q * a) * E) := by
      have : 0 ≤ Y * q ^ 6 * E := by positivity
      have : 0 ≤ CL * (Y * (q * a) * E) := by positivity
      linarith
    have e4 : 0 ≤ 16 * a * h * E + h * (CL * δ) := by positivity
    calc _ ≤ Y * (c * ((16 + CL) * (Y * (q ^ 6 + q * a) * E))) := by gcongr
      _ = _ := by ring
  linarith

end PlanarDrift.ResLarge
