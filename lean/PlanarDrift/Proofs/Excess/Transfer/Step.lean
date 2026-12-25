module

public import PlanarDrift.Proofs.Excess.Transfer.Quotient
public import PlanarDrift.Proofs.Excess.Transfer.Weight
public import PlanarDrift.Statements.Elliptic.Harmonic
public import PlanarDrift.Proofs.Bg.Harmonic.CircleMean
public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Flow.Units.Holder
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Excess.QuotientStep`: Step 1 of Lemma 12.3, one step, (12.16), §12.3. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

namespace TransferPf

open Norms

variable {ε σ s r : ℝ} {x : Plane} {β e e' : Plane → Plane} {ρ k ρ' k' : Plane → ℝ}

/-- The quotient `χ - 1`, `κ` and their equations in `3I`. -/
lemma quotient_data (hs : 0 < s) (h : IsGaugePair ε σ s r x β ρ k e ρ' k' e') :
    ∃ Dχ Dκ : Plane → Plane, IsH1 (openSquare x (3 * s)) (fun y => ρ y / ρ' y - 1) Dχ ∧
      IsH1 (openSquare x (3 * s)) (fun y => k y - ρ y / ρ' y * k' y) Dκ ∧
      (∀ᵐ y ∂volume.restrict (openSquare x (3 * s)),
        e y = flux ρ' (-k') Dχ y + (ρ y / ρ' y) • e' y + rot (Dκ y)) ∧
      IsPerturbedSol (openSquare x (3 * s)) ρ' (-k') e' 1 0 0 (fun y => e' y - e y)
        (fun y => ρ y / ρ' y - 1) Dχ := by
  obtain ⟨Dχ, Dκ, h1, h2, h3, h4⟩ := Excess.GaugeQuotient.proof x (3 * s) r s (by positivity) β e e'
    ρ k ρ' k' h.long h.short
  have := Spaces.isFiniteMeasure_openSquare x (3 * s)
  refine ⟨Dχ, Dκ, ?_, h2, h3, h4⟩
  have h5 := h1.sub (IsH1.const (1 : ℝ))
  rw [sub_zero] at h5
  exact h5

/-- The data of Proposition 6.7 and Proposition 6.9 in a square `3□ ⊆ 3I` of side `3ℓs`, §12.3. -/
lemma exists_small_data {ℓ : ℝ} (hℓ : ℓ ∈ Ioc (0 : ℝ) 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (ε σ s r : ℝ) (x : Plane) (β e e' : Plane → Plane)
      (ρ k ρ' k' : Plane → ℝ), 0 < ε → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 < s → s ≤ r →
      IsGaugePair ε σ s r x β ρ k e ρ' k' e' →
      ∀ y, openSquare y (3 * (ℓ * s)) ⊆ openSquare x (3 * s) →
        excess y (3 * (ℓ * s)) ρ' (-k') σ ≤ ENNReal.ofReal (D * ε) ∧
        ENNReal.ofReal (ℓ * s) * holderNorm (1 / 8) y (3 * (ℓ * s)) e' ≤ ENNReal.ofReal (D * ε) ∧
        ENNReal.ofReal (ℓ * s) * posNorm (1 / 10) y (3 * (ℓ * s)) (fun w => e' w - e w) ≤
          ENNReal.ofReal (D * ε) := by
  obtain ⟨C₁, h₁, H₁⟩ := TK.SquaresCover.proof
  obtain ⟨C₂, h₂, H₂⟩ := TK.PosOfDecay.proof (1 / 10) (9 / 10) (by norm_num) (by norm_num)
    (by norm_num)
  have hℓ0 := hℓ.1
  set A := C₁ * max 1 ℓ⁻¹ ^ (1 / 96 : ℝ)
  have hA : 0 < A := by positivity
  refine ⟨A + 4 + C₂ * 6, by positivity, ?_⟩
  intro ε σ s r x β e e' ρ k ρ' k' hε hσ hs hsr h y hy
  have ht : 0 < 3 * (ℓ * s) := by positivity
  have hℓs : ℓ * s ≤ s := mul_le_of_le_one_left hs.le hℓ.2
  have hts : 3 * (ℓ * s) ≤ 3 * s := by linarith only [hℓs]
  have hsmul (N : ℝ≥0∞) : ENNReal.ofReal (ℓ * s) * N ≤ ENNReal.ofReal s * N := by gcongr
  refine ⟨?_, ?_, ?_⟩
  · rw [Coarse.excess_neg]
    have h1 := H₁ y (3 * (ℓ * s)) (3 * s) σ ε ρ' k' {x} ht (by positivity) (by linarith [hσ.1])
      (h.short.isCoeff.mono hy) (by simp) (by simp [sdiff_eq_empty.2 hy])
      (by simpa using h.excess_le)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : 3 * s / (3 * (ℓ * s)) = ℓ⁻¹ := by field_simp
    rw [e1]
    calc C₁ * ε * max 1 ℓ⁻¹ ^ (1 / 96 : ℝ) = A * ε := by simp only [A]; ring
      _ ≤ _ := by gcongr; linarith
  · refine (hsmul _).trans ?_
    rw [← FlowUnits.holderNorm_smul _ _ _ hs.le]
    have h1 := (holderNorm_restrict (α := 9 / 10) (by norm_num) ht.le hts hy _).trans
      h.residual_short
    refine (holder_lower (α' := 1 / 8) (by norm_num) (by norm_num) (by norm_num) ht hε.le h1).trans
      (ENNReal.ofReal_le_ofReal ?_)
    gcongr; linarith
  · refine (hsmul _).trans ?_
    have h1 := (holderNorm_restrict (α := 9 / 10) (by norm_num) ht.le hts hy _).trans
      (source_holder h hε.le hs hsr)
    have h2 := (H₂ Plane y _ ht (fun w => s • (e' w - e w))).2
    rw [posNorm_const_smul, Real.enorm_eq_ofReal hs.le] at h2
    refine h2.trans ((mul_le_mul_right h1 _).trans ?_)
    rw [← ENNReal.ofReal_mul h₂.le]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith only [mul_pos hA hε, hε]

/-- The mean value property with the weight `ϑ`, §12.3. -/
lemma integral_weight_harmonic {y : Plane} {t : ℝ} (ht : 0 < t) {h : Plane → ℝ}
    (hh : ContDiffOn ℝ 2 h (openSquare y t)) (hΔ : ∀ x ∈ openSquare y t, Δ h x = 0) :
    ∫ x in openSquare y t, weight y t x * h x = h y * ∫ x in openSquare y t, weight y t x := by
  have hT := isTest_weight (y := y) ht
  have h1 := Bg.CircleMean.proof (openSquare y t) 0 h y (2 / 5 * t) (fun a => radial (a / t))
    (isOpen_openSquare y t) hh (fun x hx => by rw [hΔ x hx, zero_mul]) (closedBall_subset ht)
    (fun a ha => radial_eq_zero ((le_div_iff₀ ht).2 ha.le))
    (by simp only [← weight_apply]; exact hT.continuous.integrable_of_hasCompactSupport hT.compact)
  have h2 : ∀ a : ℝ, ∑' n : ℕ, (0 * a ^ 2 / 4) ^ n / (n.factorial : ℝ) ^ 2 = 1 := fun a => by
    rw [tsum_eq_single 0 fun n hn => by simp [zero_pow hn]]
    simp
  simp only [h2, mul_one, ← weight_apply] at h1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hT.eq_zero_of_notMem hx,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hT.eq_zero_of_notMem hx, zero_mul]]
  exact h1

/-- The integral against the weight of a bounded function. -/
lemma abs_integral_weight_le {y : Plane} {t : ℝ} (ht : 0 < t) {f : Plane → ℝ} {B : ℝ}
    (hf : ∀ x ∈ openSquare y t, |f x| ≤ B) :
    |∫ x in openSquare y t, weight y t x * f x| ≤ B * t ^ 2 := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := openSquare y t)
    (f := fun x => weight y t x * f x) (C := B) (Spaces.volume_openSquare_ne_top y t).lt_top
    fun x hx => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_weight_le y t x)).trans (hf x hx)
  rwa [FracNorms.volume_real_square ht, Real.norm_eq_abs] at h

lemma divergence_smul {c : ℝ} {G : Plane → Plane} {w : Plane} (hG : DifferentiableAt ℝ G w) :
    divergence (fun w => c • G w) w = c * divergence G w := by
  have h : fderiv ℝ (fun w => c • G w) w = c • fderiv ℝ G w :=
    (hG.hasFDerivAt.const_smul c).fderiv
  simp only [divergence, h, smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `exists_weight_bound` for the two functions of (12.14), in a square of side `t = τs`. -/
lemma exists_weight_bound' : ∃ C : ℝ, 0 < C ∧ ∀ (ε σ s r τ N : ℝ) (x y : Plane)
    (β e e' Df : Plane → Plane) (ρ k ρ' k' f : Plane → ℝ), 0 < ε → 0 < s → 0 < τ → τ ≤ 3 → 0 ≤ N →
    IsGaugePair ε σ s r x β ρ k e ρ' k' e' →
    closure (openSquare y (τ * s)) ⊆ openSquare x (3 * s) →
    IsH1 (openSquare y (τ * s)) f Df → funNorm (1 / 10) y (τ * s) f Df ≤ ENNReal.ofReal N →
    |∫ w in openSquare y (τ * s), weight y (τ * s) w *
        (divergence (diffField r s x e e') w - f w * (s ^ 2 * divergence e' w))| ≤
        C / τ * (τ * s) ^ 2 * ε * (1 + N) ∧
      |∫ w in openSquare y (τ * s), weight y (τ * s) w *
        (curl (diffField r s x e e') w - f w * (s ^ 2 * curl e' w))| ≤
        C / τ * (τ * s) ^ 2 * ε * (1 + N) := by
  obtain ⟨C, hC, H⟩ := exists_weight_bound
  refine ⟨2 * C, by positivity, ?_⟩
  intro ε σ s r τ N x y β e e' Df ρ k ρ' k' f hε hs hτ hτ3 hN h hcl hf hfN
  have ht : 0 < τ * s := by positivity
  have hO := isOpen_openSquare x (3 * s)
  have hsub : openSquare y (τ * s) ⊆ openSquare x (3 * s) := subset_closure.trans hcl
  have hm := (isOpen_openSquare y (τ * s)).measurableSet
  have hF := contDiffOn_diffField h
  obtain ⟨b1, b2⟩ := holderNorm_bounds (α := 9 / 10) (K := ε) (l := τ * s) (z := y) ht hε.le
    ((holderNorm_restrict (by norm_num) ht.le (by nlinarith) hsub _).trans h.residual_short)
  -- the general case
  have key : ∀ (T : (Plane → Plane) → Plane → Plane) (q : (Plane → Plane) → Plane → ℝ),
      (∀ G w, ‖T G w‖ = ‖G w‖) → (∀ G w w', ‖T G w - T G w'‖ = ‖G w - G w'‖) →
      (∀ G, ContDiffOn ℝ 1 G (openSquare x (3 * s)) →
        ContDiffOn ℝ 1 (T G) (openSquare x (3 * s))) →
      (∀ G w, DifferentiableAt ℝ G w → divergence (T G) w = q G w) →
      |∫ w in openSquare y (τ * s), weight y (τ * s) w *
        (q (diffField r s x e e') w - f w * (s ^ 2 * q e' w))| ≤
        2 * C / τ * (τ * s) ^ 2 * ε * (1 + N) := by
    intro T q h1 h2 h3 h4
    have hd : ∀ G : Plane → Plane, ContDiffOn ℝ 1 G (openSquare x (3 * s)) →
        ∀ w ∈ openSquare y (τ * s),
        DifferentiableAt ℝ G w := fun G hG w hw =>
      (hG.contDiffAt (hO.mem_nhds (hsub hw))).differentiableAt one_ne_zero
    have a := H y (τ * s) (2 * ε / τ) (2 * (ε / τ)) N (openSquare x (3 * s))
      (T (diffField r s x e e'))
      (fun w => (τ ^ 2)⁻¹ • T e' w) Df f ht (by positivity) (by positivity) hN hO hcl (h3 _ hF)
      (contDiffOn_const (c := (τ ^ 2)⁻¹).fun_smul (h3 e' h.short.contDiffOn)) hf
      (fun w hw => by
        rw [h1]
        refine (diffField_le h hε.le hs (hsub hw)).trans (le_of_eq ?_)
        field_simp) ?_ hfN
    · have e1 : ∫ w in openSquare y (τ * s), weight y (τ * s) w *
          (q (diffField r s x e e') w - f w * (s ^ 2 * q e' w)) =
          ∫ w in openSquare y (τ * s), weight y (τ * s) w *
          (divergence (T (diffField r s x e e')) w -
            f w * ((τ * s) ^ 2 * divergence (fun w => (τ ^ 2)⁻¹ • T e' w) w)) := by
        refine setIntegral_congr_fun hm fun w hw => ?_
        simp only [h4 _ w (hd _ hF w hw), divergence_smul (hd _ (h3 _ h.short.contDiffOn) w hw),
          h4 _ w (hd _ h.short.contDiffOn w hw)]
        field_simp
      rw [e1]
      refine a.trans (le_of_eq ?_)
      field_simp
    · have e2 : ∀ w, (τ * s) • (τ ^ 2)⁻¹ • T e' w = τ⁻¹ • s • T e' w := fun w => by
        simp only [smul_smul]; congr 1; field_simp
      simp only [e2]
      have hi : ‖τ⁻¹‖ = τ⁻¹ := Real.norm_of_nonneg (by positivity)
      refine holder_of_bounds (by norm_num) ht (by positivity) (fun w hw => ?_)
        fun w hw w' hw' => ?_
      · have := b1 w hw
        rw [norm_smul, hi, norm_smul, h1, ← norm_smul, div_eq_inv_mul]
        gcongr
      · have := b2 w hw w' hw'
        rw [← smul_sub, ← smul_sub, norm_smul, hi, norm_smul, h2, ← norm_smul, smul_sub,
          div_eq_inv_mul, mul_assoc]
        gcongr
  exact ⟨key id divergence (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ h => h) fun _ _ _ => rfl,
    key curlField curl norm_curlField norm_curlField_sub (fun _ h => contDiffOn_curlField h)
      fun _ _ h => divergence_curlField h⟩

end TransferPf

open Norms TransferPf in
/-- (12.16), §12.3, from the harmonic approximation. -/
theorem Excess.QuotientStep.proof_of (hH : TK.Harmonic.Stmt) : Excess.QuotientStep.Stmt := by
  intro ℓ hℓ
  obtain ⟨D, hD, HD⟩ := exists_small_data hℓ
  obtain ⟨C₁, h₁, H₁⟩ := hH
  obtain ⟨C₂, h₂, H₂⟩ := TK.Interior.proof 1
  obtain ⟨C₃, h₃, H₃⟩ := exists_weight_bound'
  obtain ⟨m, hm, Hm⟩ := exists_mass
  have hℓ0 := hℓ.1
  set B₁ := C₁ * (2 * D)
  set B₂ := C₃ / (2 * ℓ) * (1 + 2 * C₂)
  have hB₁ : 0 < B₁ := by positivity
  have hB₂ : 0 < B₂ := by positivity
  refine ⟨B₁ + (B₁ + B₂) / m, D⁻¹, by positivity, by positivity, ?_⟩
  intro ε σ s r x β e e' ρ k ρ' k' hε hσ hs hsr h y hy
  have hε0 := hε.1
  have hδ : D * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hε.2 hD.le
    rwa [mul_inv_cancel₀ hD.ne'] at this
  have hL : 0 < ℓ * s := by positivity
  have hO := isOpen_openSquare x (3 * s)
  have hO3 := isOpen_openSquare y (3 * (ℓ * s))
  obtain ⟨d1, d2, d3⟩ := HD ε σ s r x β e e' ρ k ρ' k' hε0 hσ hs hsr h y hy
  obtain ⟨Dχ, Dκ, q1, -, -, q4⟩ := quotient_data hs h
  have c3 : IsH1 (openSquare y (3 * (ℓ * s))) (fun y => ρ y / ρ' y - 1) Dχ := q1.mono hO3 hy
  have cloc : IsH1Loc (openSquare y (3 * (ℓ * s))) (fun y => ρ y / ρ' y - 1) Dχ :=
    fun z l hz => c3.mono (isOpen_openSquare z l) (subset_closure.trans hz)
  have ceq := weakSol_mono hO hy q4
  have hcoef := (h.short.isCoeff.mono hy).neg
  have h23 : openSquare y (2 * (ℓ * s)) ⊆ openSquare y (3 * (ℓ * s)) :=
      Hoelder.openSquare_mono y (by linarith)
  set f : Plane → ℝ := fun y => ρ y / ρ' y - 1 with hf
  have hAt : avgNorm 2 y (3 * (ℓ * s)) f ≠ ∞ :=
    NormsGrid.avgNorm_ne_top (by positivity) c3.memLp
  set A := (avgNorm 2 y (3 * (ℓ * s)) f).toReal with hA
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hAe : avgNorm 2 y (3 * (ℓ * s)) f = ENNReal.ofReal A := (ENNReal.ofReal_toReal hAt).symm
  have hA1 : D * ε * A + D * ε ≤ D * ε * (1 + A) := le_of_eq (by ring)
  obtain ⟨g, g1, g2, g3, g4⟩ := H₁ y (ℓ * s) σ (D * ε) ρ' (-k') e' hL (by positivity) hδ hcoef hσ
    d1 d2 1 0 0 (by norm_num) (by norm_num) le_rfl (by norm_num) _ f Dχ A (D * ε) hA0
    (by positivity) cloc ceq hAe.le d3
  obtain ⟨i1, -⟩ := H₂ y (ℓ * s) σ (D * ε) ρ' (-k') e' hL hcoef hσ (by positivity) hδ d1
    (d2.trans (ENNReal.ofReal_le_ofReal hδ)) 1 0 0 (by norm_num) (by norm_num) (by norm_num) _ f Dχ
    (A + D * ε) (by positivity) cloc ceq (by
      rw [ENNReal.ofReal_add hA0 (by positivity), hAe]; gcongr)
  have i2 : funNorm (1 / 10) y (2 * ℓ * s) f Dχ ≤ ENNReal.ofReal (C₂ * (1 + A)) := by
    rw [mul_assoc]
    exact (le_add_right le_add_self).trans (i1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (by linarith) h₂.le)))
  -- the function is close to the harmonic one
  have hfc : ContinuousOn f (openSquare y (2 * (ℓ * s))) :=
    ((continuousOn_quot h).sub continuousOn_const).mono (h23.trans hy)
  have g5 : ∀ w ∈ openSquare y (2 * (ℓ * s)), |f w - g w| ≤ B₁ * ε * (1 + A) := by
    refine abs_le_of_avgNorm_top (by positivity) (by positivity) (hfc.sub g1.continuousOn)
      ((le_add_right le_self_add).trans (g4.trans (ENNReal.ofReal_le_ofReal ?_)))
    simp only [B₁]
    have : 0 ≤ C₁ * (D * ε * (1 + A)) := by positivity
    linarith only [this]
  have h2t : 0 < 2 * (ℓ * s) := by positivity
  -- the harmonic function at the centre
  have hΔ : ∀ w ∈ openSquare y (2 * (ℓ * s)), Δ g w = 0 := fun w hw => by
    have := g2 w hw
    rw [zero_mul, neg_eq_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (by linarith [hσ.1])
  have w1 := integral_weight_harmonic h2t
    (g1.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) hΔ
  rw [Hm y _ h2t] at w1
  have hcl : closure (openSquare y (2 * ℓ * s)) ⊆ openSquare x (3 * s) := by
    rw [mul_assoc]; exact (closure_square_subset y (by linarith)).trans hy
  have w2 := (H₃ ε σ s r (2 * ℓ) (C₂ * (1 + A)) x y β e e' Dχ ρ k ρ' k' f hε0 hs (by positivity)
    (by linarith [hℓ.2]) (by positivity) h hcl
    (by rw [mul_assoc]; exact c3.mono (isOpen_openSquare _ _) h23) i2).1
  rw [mul_assoc 2 ℓ s] at w2 hcl
  have hme := (isOpen_openSquare y (2 * (ℓ * s))).measurableSet
  have w3 : ∫ w in openSquare y (2 * (ℓ * s)), weight y (2 * (ℓ * s)) w *
      (divergence (diffField r s x e e') w - f w * (s ^ 2 * divergence e' w)) =
      ∫ w in openSquare y (2 * (ℓ * s)), weight y (2 * (ℓ * s)) w * f w :=
    setIntegral_congr_fun hme fun w hw => by
      simp only [hf]
      rw [← ratio_sub_one h (hy (h23 hw))]
  rw [w3] at w2
  have w4 := abs_integral_weight_le h2t g5
  have hT := isTest_weight (y := y) h2t
  have hgi : Integrable (fun w => weight y (2 * (ℓ * s)) w * g w)
      (volume.restrict (openSquare y (2 * (ℓ * s)))) := (hT.memLp 2 _).integrable_mul g3.memLp
  have hfi : Integrable (fun w => weight y (2 * (ℓ * s)) w * f w)
      (volume.restrict (openSquare y (2 * (ℓ * s)))) :=
    (hT.memLp 2 _).integrable_mul (c3.mono (isOpen_openSquare _ _) h23).memLp
  have w5 : ∫ w in openSquare y (2 * (ℓ * s)), weight y (2 * (ℓ * s)) w * (f w - g w) =
      (∫ w in openSquare y (2 * (ℓ * s)), weight y (2 * (ℓ * s)) w * f w) -
        ∫ w in openSquare y (2 * (ℓ * s)), weight y (2 * (ℓ * s)) w * g w := by
    rw [← integral_sub hfi hgi]
    simp only [mul_sub]
  rw [w5, w1] at w4
  have hyy : y ∈ openSquare y (2 * (ℓ * s)) := fun i => by
    rw [sub_self, abs_zero]; positivity
  have w6 : |g y| ≤ (B₁ + B₂) / m * ε * (1 + A) := by
    have h6 : |g y * (m * (2 * (ℓ * s)) ^ 2)| ≤ (B₁ + B₂) * ε * (1 + A) * (2 * (ℓ * s)) ^ 2 := by
      have h7 : C₃ / (2 * ℓ) * (2 * (ℓ * s)) ^ 2 * ε * (1 + C₂ * (1 + A)) ≤
          B₂ * ε * (1 + A) * (2 * (ℓ * s)) ^ 2 := by
        have h8 : 1 + C₂ * (1 + A) ≤ (1 + 2 * C₂) * (1 + A) := by
          have : 0 ≤ C₂ * (1 + A) := mul_nonneg h₂.le (by linarith only [hA0])
          linarith only [this, hA0]
        calc _ ≤ C₃ / (2 * ℓ) * (2 * (ℓ * s)) ^ 2 * ε * ((1 + 2 * C₂) * (1 + A)) := by gcongr
          _ = _ := by simp only [B₂]; ring
      have h9 := abs_sub_abs_le_abs_sub (g y * (m * (2 * (ℓ * s)) ^ 2))
        (∫ w in openSquare y (2 * (ℓ * s)), weight y (2 * (ℓ * s)) w * f w)
      rw [abs_sub_comm (g y * _)] at h9
      linarith only [h9, w2.trans h7, w4]
    rw [abs_mul, abs_of_pos (by positivity : 0 < m * (2 * (ℓ * s)) ^ 2), ← mul_assoc] at h6
    have h10 := le_of_mul_le_mul_right h6 (by positivity)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm]
    exact h10
  rw [hAe, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hA0,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h11 := abs_sub_abs_le_abs_sub (f y) (g y)
  have h12 := g5 y hyy
  change |f y| ≤ _
  linarith only [h11, h12, w6]

end PlanarDrift
