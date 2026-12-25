module

public import PlanarDrift.Proofs.Density.AssemblyBasic
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Statements.Density.Shell
public import PlanarDrift.Statements.Density.Neighbors
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Assembly of Proposition 9.7, Step 5 (§9.3): the exponential moment of `Ξ_j^±` from the mean and
the second moment of `Y`, with the event `𝒢`. On the complement of `𝒢` the moment of twice the order
is used, from `Density.RadialAnnulus.Stmt`; it is at most a power of `g⁻¹` which depends on `β₀`, so
the power `n` in the probability of the complement, and with it `P₀`, depends on `β₀`. -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace PlanarDrift

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem sq_setIntegral_abs_le {f : Ω → ℝ} (hf : MemLp f 2 P) (A : Set Ω) :
    (∫ ω in A, |f ω| ∂P) ^ 2 ≤ P.real A * ∫ ω, f ω ^ 2 ∂P := by
  have h1 : IntegrableOn (fun ω => |f ω|) A P := (hf.integrable (by norm_num)).abs.integrableOn
  have h2 : Integrable (fun ω => f ω ^ 2) P := hf.integrable_sq
  set c := ∫ ω in A, |f ω| ∂P with hc
  set a := P.real A with ha
  have ha0 : 0 ≤ a := measureReal_nonneg
  have hs : ∫ ω in A, f ω ^ 2 ∂P ≤ ∫ ω, f ω ^ 2 ∂P :=
    setIntegral_le_integral h2 (ae_of_all _ fun _ => sq_nonneg _)
  have h3 : 0 ≤ ∫ ω in A, (a * |f ω| - c) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have h4 : ∫ ω in A, (a * |f ω| - c) ^ 2 ∂P =
      a ^ 2 * (∫ ω in A, f ω ^ 2 ∂P) - 2 * a * c * c + c ^ 2 * a := by
    have e : (fun ω => (a * |f ω| - c) ^ 2) =
        fun ω => a ^ 2 * f ω ^ 2 - 2 * a * c * |f ω| + c ^ 2 := by
      funext ω
      rw [← sq_abs (f ω)]
      ring
    have i1 : IntegrableOn (fun ω => a ^ 2 * f ω ^ 2) A P := h2.integrableOn.const_mul _
    have i2 : IntegrableOn (fun ω => 2 * a * c * |f ω|) A P := h1.const_mul _
    have i3 : IntegrableOn (fun ω => a ^ 2 * f ω ^ 2 - 2 * a * c * |f ω|) A P := i1.sub i2
    have i4 : IntegrableOn (fun _ : Ω => c ^ 2) A P := (integrable_const _).integrableOn
    rw [e, integral_add i3 i4, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      integral_const, smul_eq_mul, ← hc, measureReal_restrict_apply_univ, ← ha]
    ring
  rcases ha0.eq_or_lt with h0 | h0
  · have hA : P A = 0 := (measureReal_eq_zero_iff).1 h0.symm
    have : c = 0 := by rw [hc, Measure.restrict_eq_zero.2 hA, integral_zero_measure]
    rw [this, ← h0]
    simp
  · rw [h4] at h3
    have h5 : 0 ≤ a * (a * (∫ ω in A, f ω ^ 2 ∂P) - c ^ 2) := by nlinarith [h3]
    have h6 := nonneg_of_mul_nonneg_right h5 h0
    nlinarith [mul_le_mul_of_nonneg_left hs ha0]

/-- Step 5 of the proof of p.SC.shell. -/
theorem exp_moment_of_event {Ξ Y : Ω → ℝ} {G : Set Ω} (hG : MeasurableSet G)
    (hΞ : Measurable Ξ) (hY : MemLp Y 2 P)
    {β e m v V K x : ℝ} (hβ : 0 ≤ β) (h1 : ∀ ω ∈ G, Ξ ω ≤ Y ω + e) (h2 : ∀ ω ∈ G, β * |Y ω| ≤ 1)
    (hm : |∫ ω, Y ω ∂P| ≤ m) (hv : ∫ ω in G, Y ω ^ 2 ∂P ≤ v) (hV : ∫ ω, Y ω ^ 2 ∂P ≤ V)
    (hK : Integrable (fun ω => Real.exp (2 * (β * Ξ ω))) P)
    (hK' : ∫ ω, Real.exp (2 * (β * Ξ ω)) ∂P ≤ K)
    (hx : P.real Gᶜ ≤ x) :
    ∫ ω, Real.exp (β * Ξ ω) ∂P ≤
      Real.exp (β * e) * (1 + β * (m + √(V * x)) + β ^ 2 * v) + √(K * x) := by
  have hsq : ∀ ω, Real.exp (β * Ξ ω) ^ 2 = Real.exp (2 * (β * Ξ ω)) := fun ω => by
    rw [← Real.exp_nat_mul]; norm_num
  have hE : MemLp (fun ω => Real.exp (β * Ξ ω)) 2 P := by
    have hme : Measurable fun ω => Real.exp (β * Ξ ω) := Real.measurable_exp.comp (hΞ.const_mul β)
    rw [memLp_two_iff_integrable_sq hme.aestronglyMeasurable]
    simpa only [hsq] using hK
  have hEi : Integrable (fun ω => Real.exp (β * Ξ ω)) P := hE.integrable (by norm_num)
  have hYi : Integrable Y P := hY.integrable (by norm_num)
  have hx0 : 0 ≤ x := measureReal_nonneg.trans hx
  have hV0 : 0 ≤ V := (integral_nonneg fun _ => sq_nonneg _).trans hV
  have hK0 : 0 ≤ K := (integral_nonneg fun _ => (Real.exp_pos _).le).trans hK'
  rw [← integral_add_compl hG hEi]
  refine add_le_add ?_ ?_
  · have hq : IntegrableOn (fun ω => Real.exp (β * e) * (1 + β * Y ω + β ^ 2 * Y ω ^ 2)) G P :=
      ((((integrable_const 1).add (hYi.const_mul β)).add
        (hY.integrable_sq.const_mul (β ^ 2))).const_mul _).integrableOn
    have hle : ∫ ω in G, Real.exp (β * Ξ ω) ∂P ≤
        ∫ ω in G, Real.exp (β * e) * (1 + β * Y ω + β ^ 2 * Y ω ^ 2) ∂P := by
      refine setIntegral_mono_on hEi.integrableOn hq hG fun ω hω => ?_
      have ht : |β * Y ω| ≤ 1 := by rw [abs_mul, abs_of_nonneg hβ]; exact h2 ω hω
      have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le ht)).2
      calc Real.exp (β * Ξ ω) ≤ Real.exp (β * e + β * Y ω) :=
            Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (h1 ω hω) hβ])
        _ = Real.exp (β * e) * Real.exp (β * Y ω) := Real.exp_add _ _
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          nlinarith
    refine hle.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have i1 : IntegrableOn (fun _ : Ω => (1 : ℝ)) G P := (integrable_const _).integrableOn
    have i2 : IntegrableOn (fun ω => β * Y ω) G P := (hYi.const_mul β).integrableOn
    have i3 : IntegrableOn (fun ω => 1 + β * Y ω) G P := i1.add i2
    have i4 : IntegrableOn (fun ω => β ^ 2 * Y ω ^ 2) G P :=
      (hY.integrable_sq.const_mul (β ^ 2)).integrableOn
    rw [integral_add i3 i4, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
    have hc : ∫ ω in G, Y ω ∂P = (∫ ω, Y ω ∂P) - ∫ ω in Gᶜ, Y ω ∂P := by
      rw [← integral_add_compl hG hYi]; ring
    have hb : |∫ ω in Gᶜ, Y ω ∂P| ≤ √(V * x) := by
      refine (abs_integral_le_integral_abs).trans (Real.le_sqrt_of_sq_le ?_)
      refine (sq_setIntegral_abs_le hY Gᶜ).trans ?_
      rw [mul_comm V]
      exact mul_le_mul hx hV (integral_nonneg fun _ => sq_nonneg _) hx0
    have hG1 : P.real G ≤ 1 := measureReal_le_one
    have h5 : ∫ ω in G, Y ω ∂P ≤ m + √(V * x) := by
      rw [hc]
      linarith [(abs_le.1 hm).2, (abs_le.1 hb).1]
    nlinarith [mul_le_mul_of_nonneg_left h5 hβ, mul_le_mul_of_nonneg_left hv (sq_nonneg β)]
  · refine Real.le_sqrt_of_sq_le ?_
    have h := sq_setIntegral_abs_le hE Gᶜ
    simp only [abs_of_pos (Real.exp_pos _), hsq] at h
    refine h.trans ?_
    rw [mul_comm K]
    exact mul_le_mul hx hK' (integral_nonneg fun _ => (Real.exp_pos _).le) hx0

/-- Step 5 with an event of which only the outer measure is bounded, and integrals in `[0, ∞]`. -/
theorem lintegral_exp_le_of_event {Ξ Y Z : Ω → ℝ} (T : Set Ω) (hΞ : Measurable Ξ)
    (hY : Measurable Y) (hZ : Measurable Z) {β e m v V K x d : ℝ} (hβ : 0 ≤ β) (hx0 : 0 ≤ x)
    (h1 : ∀ ω ∈ T, Ξ ω ≤ Y ω + e) (h2 : ∀ ω ∈ T, β * |Y ω| ≤ 1) (h3 : ∀ ω ∈ T, |Y ω - Z ω| ≤ d)
    (hm : |∫ ω, Y ω ∂P| ≤ m) (hV0 : 0 ≤ V) (hv0 : 0 ≤ v) (hK0 : 0 ≤ K)
    (hV : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ ENNReal.ofReal V)
    (hv : ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P ≤ ENNReal.ofReal v)
    (hK : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * (β * Ξ ω))) ∂P ≤ ENNReal.ofReal K)
    (hx : P Tᶜ ≤ ENNReal.ofReal x) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (β * Ξ ω)) ∂P ≤ ENNReal.ofReal
      (Real.exp (β * e) * (1 + β * (m + √(V * x)) + β ^ 2 * (2 * d ^ 2 + 2 * v)) + √(K * x)) := by
  have hint : ∀ {f : Ω → ℝ} {A : ℝ}, Measurable f → (∀ ω, 0 ≤ f ω) → 0 ≤ A →
      ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal A → Integrable f P ∧ ∫ ω, f ω ∂P ≤ A := by
    intro f A hf hf0 hA h
    have hi : Integrable f P := ⟨hf.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)]; exact h.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hi, ?_⟩
    rwa [← ENNReal.ofReal_le_ofReal_iff hA,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf0)]
  obtain ⟨iY, bY⟩ := hint (hY.pow_const 2) (fun ω => sq_nonneg _) hV0 hV
  obtain ⟨iZ, bZ⟩ := hint (hZ.pow_const 2) (fun ω => sq_nonneg _) hv0 hv
  obtain ⟨iK, bK⟩ := hint ((hΞ.const_mul β).const_mul 2).exp (fun ω => (Real.exp_pos _).le) hK0 hK
  -- a measurable event inside `T`
  obtain ⟨G, hG⟩ : ∃ G, G = (toMeasurable P Tᶜ)ᶜ := ⟨_, rfl⟩
  have hGm : MeasurableSet G := hG ▸ (measurableSet_toMeasurable _ _).compl
  have hGT : G ⊆ T := by rw [hG, compl_subset_comm]; exact subset_toMeasurable _ _
  have hGx : P.real Gᶜ ≤ x := by
    rw [hG, compl_compl, measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hx0 hx
  have hGv : ∫ ω in G, Y ω ^ 2 ∂P ≤ 2 * d ^ 2 + 2 * v := by
    have i1 : Integrable (fun ω => 2 * d ^ 2 + 2 * Z ω ^ 2) P :=
      (integrable_const _).add (iZ.const_mul 2)
    calc _ ≤ ∫ ω in G, (2 * d ^ 2 + 2 * Z ω ^ 2) ∂P := by
          refine setIntegral_mono_on iY.integrableOn i1.integrableOn hGm fun ω hω => ?_
          have h4 := sq_le_sq' (by linarith [(abs_le.1 (h3 ω (hGT hω))).1])
            (abs_le.1 (h3 ω (hGT hω))).2
          nlinarith [sq_nonneg (Y ω - 2 * Z ω)]
      _ ≤ ∫ ω, (2 * d ^ 2 + 2 * Z ω ^ 2) ∂P :=
          setIntegral_le_integral i1 (ae_of_all _ fun ω => by positivity)
      _ = 2 * d ^ 2 + 2 * ∫ ω, Z ω ^ 2 ∂P := by
          rw [integral_add (integrable_const _) (iZ.const_mul 2), integral_const,
            integral_const_mul]
          simp
      _ ≤ _ := by linarith
  have h := exp_moment_of_event hGm hΞ ((memLp_two_iff_integrable_sq hY.aestronglyMeasurable).2 iY)
    hβ (fun ω hω => h1 ω (hGT hω)) (fun ω hω => h2 ω (hGT hω)) hm hGv bY iK bK hGx
  have iE : Integrable (fun ω => Real.exp (β * Ξ ω)) P := by
    have hE : MemLp (fun ω => Real.exp (β * Ξ ω)) 2 P := by
      rw [memLp_two_iff_integrable_sq (hΞ.const_mul β).exp.aestronglyMeasurable]
      refine iK.congr (ae_of_all _ fun ω => ?_)
      change _ = Real.exp (β * Ξ ω) ^ 2
      rw [← Real.exp_nat_mul]; norm_num
    exact hE.integrable (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal iE (ae_of_all _ fun ω => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal h

end Abstract

/-! ### Numbers -/

/-- The number of octaves between `r_j` and `r_{j+1}`. -/
lemma octaves_le {g : ℝ} {m : ℕ} (hg : 0 < g) (hL : 1 ≤ Real.log g⁻¹)
    (h : (2 : ℝ) ^ m ≤ 2 * g ^ (-10 : ℝ)) : (m : ℝ) ≤ 16 * Real.log g⁻¹ := by
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_rpow hg] at h1
  rw [Real.log_inv] at hL ⊢
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  by_contra! h4
  nlinarith

/-- The moment of twice the order times the probability of the exceptional event. -/
lemma exceptional_le {g β β₀ c : ℝ} {m n : ℕ} (hg : 0 < g) (hL : 1 ≤ Real.log g⁻¹) (hβ : 0 ≤ β)
    (hβ₀ : β ≤ β₀) (hc : 0 ≤ c) (hm : (m : ℝ) ≤ 16 * Real.log g⁻¹) (hn : 32 * β₀ * c + 2 ≤ n) :
    √(Real.exp (c * (2 * β) * m) * g ^ n) ≤ g := by
  have hg1 : g ≤ 1 := by
    by_contra! h
    linarith [Real.log_nonpos (inv_nonneg.2 hg.le) (inv_le_one_of_one_le₀ h.le)]
  refine Real.sqrt_le_iff.2 ⟨hg.le, ?_⟩
  have h1 : Real.exp (c * (2 * β) * m) ≤ g ^ (-(32 * β₀ * c)) := by
    rw [Real.rpow_def_of_pos hg, Real.exp_le_exp]
    rw [Real.log_inv] at hm hL
    have hb : 0 ≤ β₀ := hβ.trans hβ₀
    calc c * (2 * β) * m ≤ c * (2 * β₀) * (16 * -Real.log g) := by gcongr
      _ = _ := by ring
  calc _ ≤ g ^ (-(32 * β₀ * c)) * g ^ (n : ℝ) := by rw [Real.rpow_natCast]; gcongr
    _ = g ^ (-(32 * β₀ * c) + n) := (Real.rpow_add hg _ _).symm
    _ ≤ g ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)
    _ = g ^ 2 := by exact_mod_cast Real.rpow_natCast g 2

/-- The sum of the terms in Step 5, §9.3. -/
lemma shell_number_le {g β C₁ C₂ C₃ C₄ q : ℝ} {n : ℕ} (hg : 0 < g) (hL : 1 ≤ Real.log g⁻¹)
    (hβ : 1 ≤ β) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃) (hn : 4 ≤ n) (hq : q ≤ g) :
    Real.exp (β * (C₁ * g)) * (1 + β * (C₂ * g ^ 8 + √(C₂ * g ^ (-2 : ℝ) * g ^ n)) +
      β ^ 2 * (2 * (C₄ * g ^ (1 / 2 : ℝ)) ^ 2 + 2 * (C₃ * g * Real.log g⁻¹))) + q ≤
    Real.exp ((C₁ + C₂ + √C₂ + 2 * C₄ ^ 2 + 2 * C₃ + 1) * β ^ 2 * g * Real.log g⁻¹) := by
  have hg1 : g ≤ 1 := by
    by_contra! h
    linarith [Real.log_nonpos (inv_nonneg.2 hg.le) (inv_le_one_of_one_le₀ h.le)]
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log g⁻¹ := ⟨_, rfl⟩
  rw [← hLdef] at hL ⊢
  have hs : √(C₂ * g ^ (-2 : ℝ) * g ^ n) ≤ √C₂ * g := by
    rw [mul_assoc, Real.sqrt_mul h₂]
    gcongr
    refine Real.sqrt_le_iff.2 ⟨hg.le, ?_⟩
    calc g ^ (-2 : ℝ) * g ^ n ≤ g ^ (-2 : ℝ) * g ^ 4 := by
          gcongr ?_ * ?_
          exact pow_le_pow_of_le_one hg.le hg1 hn
      _ = g ^ 2 := by
          rw [Real.rpow_neg hg.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp
  have hh : (C₄ * g ^ (1 / 2 : ℝ)) ^ 2 = C₄ ^ 2 * g := by
    rw [mul_pow, ← Real.rpow_natCast (g ^ (1 / 2 : ℝ)), ← Real.rpow_mul hg.le]; norm_num
  rw [hh]
  obtain ⟨A, hA⟩ : ∃ A, A = β * (C₂ * g ^ 8 + √C₂ * g) +
    β ^ 2 * (2 * (C₄ ^ 2 * g) + 2 * (C₃ * g * L)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hT : 1 ≤ Real.exp (β * (C₁ * g) + A) := Real.one_le_exp (by positivity)
  have hu : g ≤ β ^ 2 * (g * L) := by
    have h5 : 1 ≤ β ^ 2 := one_le_pow₀ hβ
    have h6 : g ≤ g * L := le_mul_of_one_le_right hg.le hL
    nlinarith
  have hu' : β * g ≤ β ^ 2 * (g * L) := by
    have h6 : g ≤ g * L := le_mul_of_one_le_right hg.le hL
    have h7 : β ≤ β ^ 2 := by nlinarith
    gcongr
  have hu2 : β ^ 2 * g ≤ β ^ 2 * (g * L) := by
    gcongr; exact le_mul_of_one_le_right hg.le hL
  have h8 : g ^ 8 ≤ g := pow_le_of_le_one hg.le hg1 (by norm_num)
  calc _ ≤ Real.exp (β * (C₁ * g)) * (1 + A) + g := by
        rw [hA, ← add_assoc]; gcongr
    _ ≤ Real.exp (β * (C₁ * g)) * Real.exp A + g := by
        gcongr; linarith [Real.add_one_le_exp A]
    _ ≤ Real.exp (β * (C₁ * g) + A) * (1 + g) := by
        rw [← Real.exp_add]; nlinarith
    _ ≤ Real.exp (β * (C₁ * g) + A) * Real.exp g := by
        gcongr; linarith [Real.add_one_le_exp g]
    _ = Real.exp (β * (C₁ * g) + A + g) := (Real.exp_add _ _).symm
    _ ≤ _ := by
        rw [Real.exp_le_exp, hA]
        have t₁ := mul_le_mul_of_nonneg_left hu' h₁
        have t₂ := mul_le_mul_of_nonneg_left hu' h₂
        have t₃ := mul_le_mul_of_nonneg_left hu' (Real.sqrt_nonneg C₂)
        have t₄ := mul_le_mul_of_nonneg_left hu2 (sq_nonneg C₄)
        have t₅ : β * (C₂ * g ^ 8) ≤ C₂ * (β * g) := by
          rw [mul_left_comm]; gcongr
        nlinarith

/-! ### The proposition -/

/-- The moment of order `2β` of `Ξ_j^±`, from Lemma 9.4 (i), §9.3. -/
lemma lintegral_shellSup_le {μ : Measure Drift} {η Q γ' c α β C₀ C : ℝ} {j m : ℕ} {σ : ℝ}
    (hβ : 1 ≤ β) (hβc : 2 * β ≤ c * α)
    (hr : shellRadius η Q (j + 1) = 2 ^ m * shellRadius η Q j)
    (hS : ∀ b : Drift, shellSup η b Q j σ ≤ sSup ((fun w =>
      |ringLogMean (shellRadius η Q j) 0 w - ringLogMean (shellRadius η Q (j + 1)) 0 w|) ''
        posSols η b (annulus 0 (shellRadius η Q j / 6) (5 / 4 * shellRadius η Q (j + 1)))))
    (hN : NeighborBound μ η C₀ α (2 ^ m * shellRadius η Q j))
    (hR : NeighborBound μ η C₀ α (2 ^ m * shellRadius η Q j) → ∀ β : ℝ, 1 ≤ β → β ≤ c * α →
      ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (β * sSup ((fun w =>
        |ringLogMean (shellRadius η Q j) 0 w - ringLogMean (2 ^ m * shellRadius η Q j) 0 w|) ''
          posSols η b (annulus 0 (shellRadius η Q j / 6)
            (5 / 4 * (2 ^ m * shellRadius η Q j)))))) ∂μ ≤ ENNReal.ofReal (Real.exp (C * β * m)))
    (hC : C ≤ γ') :
    ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (2 * (β * shellSup η b Q j σ))) ∂μ ≤
      ENNReal.ofReal (Real.exp (γ' * (2 * β) * m)) := by
  refine (lintegral_mono fun b => ?_).trans ((hR hN (2 * β) (by linarith) hβc).trans ?_)
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [← mul_assoc, ← hr]
    exact mul_le_mul_of_nonneg_left (hS b) (by linarith)
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    gcongr

/-- The bound for one shell and one realization of the parameters, Step 5 with the numbers. -/
lemma shell_step {μ : Measure Drift} [IsProbabilityMeasure μ] {η Q β β₀ C₁ C₂ C₃ C₄ c σ : ℝ}
    {j m n : ℕ} (T : Set Drift) (hσ : σ = 1 ∨ σ = -1) (hg : 0 < shellCoupling η Q j)
    (hL : 1 ≤ Real.log (shellCoupling η Q j)⁻¹) (hβ : 1 ≤ β) (hβ₀ : β ≤ β₀) (h₁ : 0 ≤ C₁)
    (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃) (hc : 0 ≤ c) (hn : 4 ≤ n) (hn' : 32 * β₀ * c + 2 ≤ n)
    (hm : (m : ℝ) ≤ 16 * Real.log (shellCoupling η Q j)⁻¹)
    (hΞ : Measurable fun b : Drift => shellSup η b Q j σ)
    (hY : Measurable fun b : Drift => shellModel η b Q j) (hZ : Measurable (shellLinear μ η Q j))
    (k₁ : ∀ b ∈ T, shellSup η b Q j σ ≤ σ * shellModel η b Q j + C₁ * shellCoupling η Q j)
    (k₂ : ∀ b ∈ T, β * |shellModel η b Q j| ≤ 1)
    (k₃ : ∀ b ∈ T, |shellModel η b Q j - shellLinear μ η Q j b| ≤
      C₄ * shellCoupling η Q j ^ (1 / 2 : ℝ))
    (k₄ : |∫ b : Drift, shellModel η b Q j ∂μ| ≤ C₂ * shellCoupling η Q j ^ 8)
    (k₅ : ∫⁻ b : Drift, ENNReal.ofReal (shellModel η b Q j ^ 2) ∂μ ≤
      ENNReal.ofReal (C₂ * shellCoupling η Q j ^ (-2 : ℝ)))
    (k₆ : ∫⁻ b, ENNReal.ofReal (shellLinear μ η Q j b ^ 2) ∂μ ≤
      ENNReal.ofReal (C₃ * shellCoupling η Q j * Real.log (shellCoupling η Q j)⁻¹))
    (k₇ : ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (2 * (β * shellSup η b Q j σ))) ∂μ ≤
      ENNReal.ofReal (Real.exp (c * (2 * β) * m)))
    (k₈ : μ Tᶜ ≤ ENNReal.ofReal (shellCoupling η Q j ^ n)) :
    ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (β * shellSup η b Q j σ)) ∂μ ≤
      ENNReal.ofReal (Real.exp ((C₁ + C₂ + √C₂ + 2 * C₄ ^ 2 + 2 * C₃ + 1) * β ^ 2 *
        shellCoupling η Q j * Real.log (shellCoupling η Q j)⁻¹)) := by
  have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> simp [h]
  have h := lintegral_exp_le_of_event (P := μ) (Ξ := fun b : Drift => shellSup η b Q j σ)
    (Y := fun b : Drift => σ * shellModel η b Q j) (Z := fun b => σ * shellLinear μ η Q j b)
    (m := C₂ * shellCoupling η Q j ^ 8) (V := C₂ * shellCoupling η Q j ^ (-2 : ℝ))
    (v := C₃ * shellCoupling η Q j * Real.log (shellCoupling η Q j)⁻¹) T hΞ
    (hY.const_mul σ) (hZ.const_mul σ) (by linarith : 0 ≤ β) (by positivity) k₁
    (fun b hb => by rw [abs_mul, hσ1, one_mul]; exact k₂ b hb)
    (fun b hb => by rw [← mul_sub, abs_mul, hσ1, one_mul]; exact k₃ b hb)
    (by rw [integral_const_mul, abs_mul, hσ1, one_mul]; exact k₄) (by positivity)
    (by positivity) (Real.exp_pos _).le (by simpa only [mul_pow, hσ2, one_mul] using k₅)
    (by simpa only [mul_pow, hσ2, one_mul] using k₆) k₇ k₈
  exact h.trans (ENNReal.ofReal_le_ofReal (shell_number_le hg hL hβ h₁ h₂ h₃ hn
    (exceptional_le hg hL (by linarith) hβ₀ hc hm hn')))

/-- `β |Y| ≤ 1` on the event, §9.3, for small `g`. -/
lemma eventually_shell_small (β₀ C : ℝ) (hβ₀ : 0 ≤ β₀) (hC : 0 ≤ C) :
    ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), ∀ Y Z β : ℝ, 0 ≤ β → β ≤ β₀ → |Y - Z| ≤ C * g ^ (1 / 2 : ℝ) →
      |Z| ≤ C * g ^ (2 / 5 : ℝ) * Real.log g⁻¹ → β * |Y| ≤ 1 := by
  filter_upwards [eventually_log_pow_mul_rpow_le (2 * β₀ * C) 1 (a := 2 / 5) (b := 0)
    (by norm_num), eventually_pos, eventually_le one_pos, eventually_le_log_inv 1]
    with g h hg hg1 hL Y Z β hβ hββ h1 h2
  rw [pow_one, Real.rpow_zero] at h
  have h3 : g ^ (1 / 2 : ℝ) ≤ g ^ (2 / 5 : ℝ) * Real.log g⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hL)
  have h4 : |Y| ≤ 2 * C * (g ^ (2 / 5 : ℝ) * Real.log g⁻¹) := by
    have h5 : |Y| ≤ |Y - Z| + |Z| := by simpa using abs_add_le (Y - Z) Z
    have h6 : C * g ^ (1 / 2 : ℝ) ≤ C * (g ^ (2 / 5 : ℝ) * Real.log g⁻¹) := by gcongr
    linarith
  calc β * |Y| ≤ β₀ * (2 * C * (g ^ (2 / 5 : ℝ) * Real.log g⁻¹)) := by gcongr
    _ = 2 * β₀ * C * Real.log g⁻¹ * g ^ (2 / 5 : ℝ) := by ring
    _ ≤ 1 := h

/-- The quotient `r_{j+1}/r_j` is a power of two, at most `2 g⁻¹⁰`. -/
lemma exists_ratio {r r' g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (h : ∃ i : ℕ, r = 2 ^ i)
    (h' : ∃ i : ℕ, r' = 2 ^ i) (h₁ : g ^ (-10 : ℝ) * r ≤ r') (h₂ : r' < 2 * g ^ (-10 : ℝ) * r) :
    ∃ m : ℕ, r' = 2 ^ m * r ∧ (2 : ℝ) ^ m ≤ 2 * g ^ (-10 : ℝ) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨i', hi'⟩ := h'
  have hr : 0 < r := by rw [hi]; positivity
  have h3 : r ≤ r' := (le_mul_of_one_le_left hr.le
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num))).trans h₁
  have h4 : i ≤ i' := by
    rw [hi, hi'] at h3
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
  have h5 : r' = 2 ^ (i' - i) * r := by rw [hi, hi', ← pow_add, Nat.sub_add_cancel h4]
  exact ⟨i' - i, h5, by rw [h5] at h₂; exact (lt_of_mul_lt_mul_right h₂ hr.le).le⟩

lemma measurableSet_shell (η Q : ℝ) (j : ℕ) : MeasurableSet (shell η Q j) :=
  ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)).measurableSet

/-- Proposition 9.7, Step 5, §9.3. -/
theorem Density.Shell.proof_of (hE : Density.ShellEvent.Stmt) (hM : Density.ShellMean.Stmt)
    (hA : Density.ShellAgree.Stmt) (hZ : Density.ShellSecond.Stmt) (hO : Density.ShellOctaves.Stmt)
    (hS : Density.ShellSup.Stmt) (hG : Density.ShellLengths.Stmt)
    (hR : Density.RadialAnnulus.Stmt) (hN : Density.Neighbors.Stmt) : Density.Shell.Stmt := by
  intro μ _ Q hQ
  have hQ0 := hQ.nondegenerate
  obtain ⟨CE, hE⟩ := hE μ Q hQ
  obtain ⟨CM, PM, hM⟩ := hM μ Q hQ
  obtain ⟨CZ, PZ, hZ⟩ := hZ μ Q hQ
  obtain ⟨CA, γA, hγA, hA⟩ := hA CE
  obtain ⟨δ₀, hδ₀, hO⟩ := hO
  obtain ⟨CO, γO, hγO, hO⟩ := hO CE
  obtain ⟨γS, hγS, hS⟩ := hS
  obtain ⟨_, γG, hγG, hG⟩ := hG
  obtain ⟨C₀, PN, -, hN⟩ := hN μ Q hQ
  obtain ⟨CR, c, hc, hR⟩ := hR C₀
  -- nonnegative constants
  obtain ⟨C₁, h₁, h₁'⟩ : ∃ C : ℝ, 0 ≤ C ∧ CA ≤ C := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C₂, h₂, h₂'⟩ : ∃ C : ℝ, 0 ≤ C ∧ CM ≤ C := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C₃, h₃, h₃'⟩ : ∃ C : ℝ, 0 ≤ C ∧ CZ ≤ C := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C₄, h₄, h₄'⟩ : ∃ C : ℝ, 0 ≤ C ∧ CO ≤ C := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨c', hc', hcR⟩ : ∃ C : ℝ, 0 ≤ C ∧ CR ≤ C := ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨C₁ + C₂ + √C₂ + 2 * C₄ ^ 2 + 2 * C₃ + 1, fun β₀ hβ₀ => ?_⟩
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, 4 ≤ n ∧ 32 * β₀ * c' + 2 ≤ n :=
    ⟨max 4 ⌈32 * β₀ * c' + 2⌉₊, le_max_left _ _, (Nat.le_ceil _).trans (by
      exact_mod_cast le_max_right _ _)⟩
  obtain ⟨α, hα, hαc⟩ : ∃ α : ℝ, 1 ≤ α ∧ 2 * β₀ ≤ c * α :=
    ⟨max 1 (2 * β₀ / c), le_max_left _ _, by rw [← div_le_iff₀' hc]; exact le_max_right _ _⟩
  obtain ⟨PE, hE⟩ := hE δ₀ hδ₀ n
  have hg := UnderInduction.of_eventually (μ := μ) (P₀ := 0) hQ0
    (((eventually_le hγA).and (eventually_le hγO)).and (((eventually_le hγS).and
      (eventually_le hγG)).and (((eventually_le one_pos).and (eventually_le_log_inv 1)).and
        (eventually_shell_small β₀ C₄ (by linarith) h₄))))
  refine ⟨_, (((hE.and hM).and (hZ.and (hN α hα))).and hg).mono le_rfl ?_⟩
  rintro Cst P η R - hη hR1 ⟨⟨⟨k₁, k₂⟩, k₃, k₄⟩, k₅⟩ j hj β hβ σ hσ
  obtain ⟨-, ⟨e₁, e₂⟩, ⟨e₃, e₄⟩, -, -⟩ := k₅ 1
  obtain ⟨hg0, -, -, ⟨hg1, hL⟩, hsm⟩ := k₅ (shellRadius η Q j)
  have hg0' : 0 < shellCoupling η Q j := hg0
  have hGj := hG η Q hη hQ0 e₄
  obtain ⟨hi, -, l₁, l₂, -⟩ := hGj.2.2 j _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨hi', -⟩ := hGj.2.2 (j + 1) _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨m, hm, hm'⟩ := exists_ratio hg0' hg1 hi hi' l₁ l₂
  have hr1 : 1 ≤ shellRadius η Q j := by
    obtain ⟨i, hi⟩ := hi
    rw [hi]; exact one_le_pow₀ (by norm_num)
  have hr' : 0 ≤ shellRadius η Q (j + 1) := by rw [hm]; positivity
  have hrR : 2 ^ m * shellRadius η Q j ≤ R := by
    rw [← hm]
    exact (le_mul_of_one_le_left hr'
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg0' hg1 (by norm_num))).trans hj
  obtain ⟨s₁, s₂, -⟩ := hS η Q hη hQ0 e₃ σ hσ
  obtain ⟨m₁, m₂, m₃⟩ := k₂ j hj
  obtain ⟨z₁, z₂⟩ := k₃ j hj
  have hL0 : 0 ≤ Real.log (shellCoupling η Q j)⁻¹ := zero_le_one.trans hL
  have hoct : ∀ b ∈ {b : Drift | IsTypicalShell μ η Q CE δ₀ j b},
      |shellModel η b Q j - shellLinear μ η Q j b| ≤ C₄ * shellCoupling η Q j ^ (1 / 2 : ℝ) ∧
      |shellLinear μ η Q j b| ≤
        C₄ * shellCoupling η Q j ^ (2 / 5 : ℝ) * Real.log (shellCoupling η Q j)⁻¹ := by
    intro b hb
    obtain ⟨o₁, o₂⟩ := hO μ η Q j b hη hQ0 e₂ hb
    exact ⟨o₁.trans (by gcongr), o₂.trans (by gcongr)⟩
  refine shell_step (β₀ := β₀) (c := c') (m := m) (n := n)
    {b : Drift | IsTypicalShell μ η Q CE δ₀ j b} hσ hg0' hL hβ.1 hβ.2 h₁ h₂ h₃ hc' hn hn'
    (octaves_le hg0' hL hm')
    ((s₂ j).mono (Drift.sigma_le (measurableSet_shell η Q j)) le_rfl) m₁ z₁
    (fun b hb => (hA μ η Q δ₀ j b hη hQ0 e₁ hb σ hσ).trans (by gcongr))
    (fun b hb => hsm _ _ β (by linarith [hβ.1]) hβ.2 (hoct b hb).1 (hoct b hb).2)
    (fun b hb => (hoct b hb).1) (m₂.trans (by gcongr))
    (m₃.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
    (z₂.trans (ENNReal.ofReal_le_ofReal (by gcongr))) ?_ (k₁ j hj)
  refine lintegral_shellSup_le hβ.1 (by linarith [hβ.2]) hm (fun b => (s₁ b j).2)
    (fun r h0 h1 => k₄ r h0 (h1.trans hrR)) (hR μ Q hQ η α _ m 0 hη.le hα hr1) hcR

end PlanarDrift
