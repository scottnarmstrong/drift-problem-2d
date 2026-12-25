module

public import PlanarDrift.Proofs.Flow.CouplingB.FourSums
public import PlanarDrift.Proofs.Flow.CouplingB.LongBond
public import PlanarDrift.Proofs.Flow.Space.MeanCorrection

/-! `Flow.FourLong.Stmt` (`u.s7.count`, Steps 4 and 5 of Proposition 7.10, §7.6): the four
pairings `AB|AB`, `AB|BA`, `A|BAB` and `ABA|B`. -/

public section

open MeasureTheory Set
open PlanarDrift.FlowCoup (exists_integral)

namespace PlanarDrift

namespace CouplingB

/-- The sum of the four pairings, up to the sum of the errors. -/
theorem four_terms {ℓ : ℕ} {a : ℝ} {μ : Measure Drift} [IsProbabilityMeasure μ] {Q A : ℝ}
    (hμ : IsDriftLaw μ Q) {D : Drift → Op ℓ} (hD : IsCorrection ℓ A D)
    (hc : Centred ℓ a μ (centredAt μ D)) {I : SourceSpace →L[ℝ] ℝ} (hI : ∀ u, I u = u.integral)
    {K K' : ℝ} {β β' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {ψ ψ' : SourceSpace →L[ℝ] ℝ}
    (hψK : ∀ u, ψ u = meanFunctional K β u) (hψK' : ∀ u, ψ' u = meanFunctional K' β' u)
    {t t' : (Fin 2 → ℤ) → Fin 2 → ℝ} {w δ ρ : (Fin 2 → ℤ) → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hw : ∀ s, 0 ≤ w s) (hδ : ∀ s, 0 ≤ δ s) (hρ : ∀ s, 0 ≤ ρ s)
    (hS : Summable fun s => w s ^ 2) (hSS : Summable fun s => w s ^ 2 * δ s * ρ s)
    (hψ : ∀ s, Approx p (δ s) (ρ s) ψ ψ' I I)
    (hh : ∀ s, Approx p (δ s) (ρ s) (linearHat K β (∫ d, D d ∂μ) 0)
      (linearHat K' β' (∫ d, D d ∂μ) 0) (LocalSpace.coord ℓ 0) (LocalSpace.coord ℓ 0))
    (hβ : ∀ (s x : Fin 2 → ℤ) (c : ℝ), (c = 1 ∧ ‖x - s‖ ≤ 2 * ℓ ∨ c = -1 ∧ ‖x + s‖ ≤ 2 * ℓ) →
      OscApprox (p * w s) (δ s) (ρ s) (β x) (β' x) (slopeBond ℓ I fun j => c * t s j)
        (slopeBond ℓ I fun j => c * t' s j)) :
    |((pairingTerm (m := 1) (m' := 1) μ K' β' D letOne -
          pairingTerm (m := 1) (m' := 1) μ K β D letOne) +
        (pairingTerm (m := 1) (m' := 1) μ K' β' D letTwo -
          pairingTerm (m := 1) (m' := 1) μ K β D letTwo) +
        (pairingTerm (m := 0) (m' := 2) μ K' β' D letThree -
          pairingTerm (m := 0) (m' := 2) μ K β D letThree) +
        (pairingTerm (m := 2) (m' := 0) μ K' β' D letFour -
          pairingTerm (m := 2) (m' := 0) μ K β D letFour)) -
      ∑' s, leadingStrength μ D ^ 2 * ((t' s 1 ^ 2 - 2 * t' s 0 ^ 2) -
        (t s 1 ^ 2 - 2 * t s 0 ^ 2))| ≤
      4 * ((2 * ℓ + 1) ^ 4 * (1024 * a ^ 4 * p ^ 6 * ∑' s, w s ^ 2 * δ s * ρ s)) := by
  set Z := leadingStrength μ D
  set S : (Fin 2 → ℤ) → ℝ := fun s => 1024 * a ^ 4 * p ^ 6 * w s ^ 2 with hSdef
  have ha : 0 ≤ a ^ 4 := by positivity
  have S0 : ∀ s, 0 ≤ S s := fun s => by positivity
  have S1 : Summable S := hS.mul_left _
  have e1 : ∀ s, S s * δ s * ρ s = 1024 * a ^ 4 * p ^ 6 * (w s ^ 2 * δ s * ρ s) := fun s => by
    simp only [hSdef]; ring
  have S2 : Summable fun s => S s * δ s * ρ s := by simp only [e1]; exact hSS.mul_left _
  have S3 : ∑' s, S s * δ s * ρ s = 1024 * a ^ 4 * p ^ 6 * ∑' s, w s ^ 2 * δ s * ρ s := by
    simp only [e1]; exact tsum_mul_left
  have key := fun (s r v : Fin 2 → ℤ) (hr : ‖r‖ ≤ ℓ) (hv : ‖v‖ ≤ ℓ) (A A' B B' : Op ℓ)
    (n1 : ‖A‖ ≤ a) (n2 : ‖A'‖ ≤ a) (n3 : ‖B‖ ≤ a) (n4 : ‖B'‖ ≤ a)
    (o1 : A (LocalSpace.one ℓ) = 0) (o2 : A' (LocalSpace.one ℓ) = 0)
    (o3 : B (LocalSpace.one ℓ) = 0) (o4 : B' (LocalSpace.one ℓ) = 0) =>
    approx_terms hp (hw s) (hδ s) (hρ s) (hψ s) (hh s) (hβ s) hr hv n1 n2 n3 n4 o1 o2 o3 o4
  obtain ⟨u1, v1⟩ := (isTerm_one a β ψ (linearHat K β (∫ d, D d ∂μ) 0)).sum_sub hμ hD hc hI
    (isTerm_one a β' ψ' (linearHat K' β' (∫ d, D d ∂μ) 0)) S0 hδ hρ S1 S2
    fun s r v hr hv A A' B B' n1 n2 n3 n4 o1 o2 o3 o4 =>
      (key s r v hr hv A A' B B' n1 n2 n3 n4 o1 o2 o3 o4).1
  obtain ⟨u2, v2⟩ := (isTerm_two a β ψ (linearHat K β (∫ d, D d ∂μ) 0)).sum_sub hμ hD hc hI
    (isTerm_two a β' ψ' (linearHat K' β' (∫ d, D d ∂μ) 0)) S0 hδ hρ S1 S2
    fun s r v hr hv A A' B B' n1 n2 n3 n4 o1 o2 o3 o4 =>
      (key s r v hr hv A A' B B' n1 n2 n3 n4 o1 o2 o3 o4).2.1
  obtain ⟨u3, v3⟩ := (isTerm_three a β ψ (linearHat K β (∫ d, D d ∂μ) 0)).sum_sub hμ hD hc hI
    (isTerm_three a β' ψ' (linearHat K' β' (∫ d, D d ∂μ) 0)) S0 hδ hρ S1 S2
    fun s r v hr hv A A' B B' n1 n2 n3 n4 o1 o2 o3 o4 =>
      (key s r v hr hv A A' B B' n1 n2 n3 n4 o1 o2 o3 o4).2.2.1
  obtain ⟨u4, v4⟩ := (isTerm_four a β ψ (linearHat K β (∫ d, D d ∂μ) 0)).sum_sub hμ hD hc hI
    (isTerm_four a β' ψ' (linearHat K' β' (∫ d, D d ∂μ) 0)) S0 hδ hρ S1 S2
    fun s r v hr hv A A' B B' n1 n2 n3 n4 o1 o2 o3 o4 =>
      (key s r v hr hv A A' B B' n1 n2 n3 n4 o1 o2 o3 o4).2.2.2
  have hsum : ∑' s, Z ^ 2 * ((t' s 1 ^ 2 - 2 * t' s 0 ^ 2) - (t s 1 ^ 2 - 2 * t s 0 ^ 2)) =
      ∑' s, (leadForm Z 1 idxOne (t' s) - leadForm Z 1 idxOne (t s)) +
      ∑' s, (leadForm Z (-1) idxTwo (t' s) - leadForm Z (-1) idxTwo (t s)) +
      ∑' s, (leadForm Z (-1) idxThree (t' s) - leadForm Z (-1) idxThree (t s)) +
      ∑' s, (leadForm Z (-1) idxFour (t' s) - leadForm Z (-1) idxFour (t s)) := by
    rw [← u1.tsum_add u2, ← (u1.add u2).tsum_add u3, ← ((u1.add u2).add u3).tsum_add u4]
    refine tsum_congr fun s => ?_
    rw [mul_sub, ← leadForm_sum, ← leadForm_sum]
    ring
  rw [hsum, pairing_one μ K β D hψK, pairing_one μ K' β' D hψK', pairing_two μ K β D hψK,
    pairing_two μ K' β' D hψK', pairing_three μ K β D hψK, pairing_three μ K' β' D hψK',
    pairing_four μ K β D hψK, pairing_four μ K' β' D hψK', ← S3]
  rw [abs_le] at v1 v2 v3 v4 ⊢
  constructor <;> linarith [v1.1, v1.2, v2.1, v2.2, v3.1, v3.2, v4.1, v4.2]

/-- The arithmetic of the constants: `x` stands for `g^{49/100} K`, `k` for `K⁻¹`. -/
theorem final_bound {Q ε x k l A p C₀ n U₀ E Z q T₀ T₁ X : ℝ} (hQ : 3 ≤ Q) (hε : 0 ≤ ε)
    (hx : 0 ≤ x) (hk : 0 ≤ k) (hl : 0 ≤ l) (hlQ : l ≤ Q) (hA : 0 ≤ A) (hAQ : A ≤ Q * ε) (hp : 0 ≤ p)
    (hpQ : p ≤ Q) (hC : 0 ≤ C₀) (hCQ : C₀ ≤ Q) (hn : 0 ≤ n) (hnQ : n ≤ Q)
    (hU0 : 0 ≤ U₀) (hU : U₀ ≤ C₀ * l ^ 2 * (9 * (2 * x) + 33 * k)) (hEQ : E ≤ 7 * Q)
    (hZ : |Z| ≤ (2 * l + 1) ^ 2 * (n * (2 * A * (2 * l))) ^ 2) (h0 : |T₀ - q| ≤ E * k)
    (h1 : |T₁ - q| ≤ E * k)
    (hX : |X - Z ^ 2 * (T₁ - 2 * T₀)| ≤
      4 * ((2 * l + 1) ^ 4 * (1024 * (2 * A) ^ 4 * p ^ 6 * U₀))) :
    |X + Z ^ 2 * q| ≤ 200000000 * Q ^ 17 * (ε ^ 4 * k + ε ^ 4 * x) := by
  have hQ0 : 0 < Q := by linarith
  have hl3 : 2 * l + 1 ≤ 3 * Q := by linarith
  have z1 : |Z| ≤ 144 * Q ^ 8 * ε ^ 2 := by
    calc |Z| ≤ (3 * Q) ^ 2 * (Q * (2 * (Q * ε) * (2 * Q))) ^ 2 := hZ.trans (by gcongr)
      _ = _ := by ring
  have z2 : Z ^ 2 ≤ 20736 * Q ^ 16 * ε ^ 4 := by
    rw [← sq_abs]
    calc |Z| ^ 2 ≤ (144 * Q ^ 8 * ε ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have s1 : U₀ ≤ 33 * Q ^ 3 * (k + x) := by
    calc U₀ ≤ C₀ * l ^ 2 * (33 * (k + x)) := hU.trans (by gcongr; linarith)
      _ ≤ Q * Q ^ 2 * (33 * (k + x)) := by gcongr
      _ = _ := by ring
  have x1 : |X - Z ^ 2 * (T₁ - 2 * T₀)| ≤ 175177728 * Q ^ 17 * (ε ^ 4 * k + ε ^ 4 * x) := by
    calc _ ≤ 4 * ((3 * Q) ^ 4 * (1024 * (2 * (Q * ε)) ^ 4 * Q ^ 6 * (33 * Q ^ 3 * (k + x)))) :=
          hX.trans (by gcongr)
      _ = _ := by ring
  have m1 : |Z ^ 2 * ((T₁ - q) - 2 * (T₀ - q))| ≤ 435456 * Q ^ 17 * (ε ^ 4 * k) := by
    have h2 : |(T₁ - q) - 2 * (T₀ - q)| ≤ 21 * Q * k := by
      have h3 : E * k ≤ 7 * Q * k := by gcongr
      rw [abs_le] at h0 h1 ⊢
      constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
    rw [abs_mul, abs_of_nonneg (sq_nonneg Z)]
    calc _ ≤ 20736 * Q ^ 16 * ε ^ 4 * (21 * Q * k) := by gcongr
      _ = _ := by ring
  have e : X + Z ^ 2 * q = (X - Z ^ 2 * (T₁ - 2 * T₀)) + Z ^ 2 * ((T₁ - q) - 2 * (T₀ - q)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add x1 m1).trans ?_)
  have y1 : 0 ≤ Q ^ 17 * (ε ^ 4 * k) := by positivity
  have y2 : 0 ≤ Q ^ 17 * (ε ^ 4 * x) := by positivity
  linarith

end CouplingB

open CouplingB in
theorem Flow.FourLong.proof_of (hM : Flow.MeanBond.Stmt) (hDot : Flow.MeanDot.Stmt)
    (hS : Flow.MeanSum.Stmt) : Flow.FourLong.Stmt := by
  have hL := Flow.LongBond.proof_of hM hDot
  have hMC := Flow.MeanCorrection.proof
  intro L
  obtain ⟨I, hI⟩ := exists_integral
  obtain ⟨C₁, g₁, hg₁, h1⟩ := exists_oscApprox hL hM hDot hI L
  obtain ⟨C₂, g₂, hg₂, h2⟩ := exists_mean_approx hS hI L
  obtain ⟨C₃, hC₃, h3⟩ := exists_error_sum
  obtain ⟨C₄, hC₄, h4⟩ := exists_slope_sum
  obtain ⟨C₅, h5⟩ := Flow.LatticeGreen.proof
  obtain ⟨N, hN⟩ := exists_constant L (C₁ + C₂ + L + (C₅ * L ^ C₅ + C₅ * L)) (C₃ + C₄) ‖I‖
  refine ⟨200000000 * N ^ 17 + 17 * N, min g₁ g₂, by positivity,
    fun g σ K K' A ℓ R R' D μ _ Q₀ hg hT hμ hD => ?_⟩
  obtain ⟨hQ3, q0, q3, q5, q6, -⟩ := hN g σ K K' A ℓ R R' hT
  have hr := hT.range
  have hg01 := hr.g_mem
  set Q := logs N g with hQ
  set ε := g ^ (49 / 100 : ℝ) with hε
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hg01.1.le _
  have hℓ : 1 ≤ ℓ := by have := hr.three_le; omega
  have hK := hr.length_mem.1
  have hK0 : 0 < K := by linarith
  have hTm : IsMeanCorrection ℓ A (∫ b, D b ∂μ) := (hMC μ Q₀ hμ ℓ A D hℓ hD).1.2
  have hc := centred_of hMC hμ hℓ hD
  -- the constants
  set p := logs (C₁ + C₂) g with hp
  have hp0 : 0 ≤ p := by
    rw [hp, logs_eq]
    have := one_le_lam hg01
    positivity
  have hpQ : p ≤ Q := (logs_mono hg01 (by omega)).trans q0
  have hLQ : logs L g ≤ Q := (logs_mono hg01 (by omega)).trans q0
  have h5Q : C₅ * (ℓ : ℝ) ^ C₅ ≤ Q := by
    calc C₅ * (ℓ : ℝ) ^ C₅ ≤ C₅ * logs L g ^ C₅ := by gcongr; exact hr.side_le
      _ ≤ logs (C₅ * L ^ C₅ + C₅ * L) g := mul_logs_pow_le L C₅ C₅ hg01
      _ ≤ _ := (logs_mono hg01 (by omega)).trans q0
  -- the approximations
  obtain ⟨⟨ψ, ψ', hψ, hψ', aψ⟩, ah⟩ := h2 g σ K K' A ℓ R R' _ (hg.trans (min_le_right _ _)) hT hTm
  have aβ := h1 g σ K K' A ℓ R R' _ (hg.trans (min_le_left _ _)) hT hTm
  have hδ : ∀ s, 0 ≤ relErr (2 * (ε * K)) ℓ s := fun s => relErr_nonneg (by positivity) ℓ s
  have hw : ∀ s, 0 ≤ Bg.weight 1 (1 / 10) (K' + ℓ) s := fun s => weight_nonneg _ _ _ _
  obtain ⟨w1, w2, w3⟩ := h3 K K' (2 * (ε * K)) ℓ hK hT.le hT.le_two hℓ (by positivity)
  have hC12 : logs C₁ g ≤ p := logs_mono hg01 (by omega)
  have hC22 : logs C₂ g ≤ p := logs_mono hg01 (by omega)
  have hC10 : 0 ≤ logs C₁ g := by
    rw [logs_eq]
    have := one_le_lam hg01
    positivity
  have key := four_terms (β := lawBond μ K R D) (β' := lawBond μ K' R' D) hμ hD hc hI hψ hψ'
    (t := fun s j => (1 - (K ^ 2)⁻¹) * farSlope σ K ℓ j s)
    (t' := fun s j => (1 - (K' ^ 2)⁻¹) * farSlope σ K' ℓ j s) hp0 hw hδ (rate_nonneg K) w1 w2
    (fun s => (aψ s).mono hC22 (hδ s) (rate_nonneg K s))
    (fun s => (ah s).mono hC22 (hδ s) (rate_nonneg K s))
    (fun s x c hx => by
      have h6 := (aβ s x c hx).mono (mul_nonneg hC10 (hw s))
        (mul_le_mul_of_nonneg_right hC12 (hw s)) (hδ s) le_rfl (rate_nonneg K s)
      have e7 : ∀ γ k : ℝ, (fun j => c * (γ * farSlope σ k ℓ j s)) =
          fun j => γ * (c * farSlope σ k ℓ j s) := fun γ k => funext fun j => mul_left_comm _ _ _
      rw [e7, e7]
      exact h6)
  -- the sums of the squares
  have t := fun j => slope_sum_sub (ℓ := ℓ) (q := (4 * Real.pi * σ ^ 2)⁻¹ * Real.log (K' / K))
    (E := C₅ * (ℓ : ℝ) ^ C₅) j hr.sigma_mem hK hT.le hℓ hC₄ h4
    (h5 σ K K' ℓ j hr.sigma_mem hK hT.le hT.le_two hℓ).2
  rw [finsum_long_two, finsum_long_three, finsum_long_four]
  have hsum : ∑' s, leadingStrength μ D ^ 2 *
      ((((1 - (K' ^ 2)⁻¹) * farSlope σ K' ℓ 1 s) ^ 2 -
        2 * ((1 - (K' ^ 2)⁻¹) * farSlope σ K' ℓ 0 s) ^ 2) -
      (((1 - (K ^ 2)⁻¹) * farSlope σ K ℓ 1 s) ^ 2 -
        2 * ((1 - (K ^ 2)⁻¹) * farSlope σ K ℓ 0 s) ^ 2)) = leadingStrength μ D ^ 2 *
      (∑' s, (((1 - (K' ^ 2)⁻¹) * farSlope σ K' ℓ 1 s) ^ 2 -
        ((1 - (K ^ 2)⁻¹) * farSlope σ K ℓ 1 s) ^ 2) -
      2 * ∑' s, (((1 - (K' ^ 2)⁻¹) * farSlope σ K' ℓ 0 s) ^ 2 -
        ((1 - (K ^ 2)⁻¹) * farSlope σ K ℓ 0 s) ^ 2)) := by
    rw [tsum_mul_left, ← tsum_mul_left (a := (2 : ℝ)), ← (t 1).1.tsum_sub ((t 0).1.mul_left 2)]
    congr 1
    refine tsum_congr fun s => ?_
    ring
  rw [hsum] at key
  have fin := final_bound (x := ε * K) (k := K⁻¹) hQ3 hε0 (by positivity) (by positivity)
    (Nat.cast_nonneg ℓ) q6 hr.size_nonneg
    (hr.size_le.trans (mul_le_mul_of_nonneg_right hLQ hε0)) hp0 hpQ hC₃ (by linarith)
    (norm_nonneg I) q5 (tsum_nonneg fun s => mul_nonneg (mul_nonneg (sq_nonneg _) (hδ s))
      (rate_nonneg K s)) w3 (E := C₅ * (ℓ : ℝ) ^ C₅ + 6 * C₄) (by linarith)
    (abs_leadingStrength_le hc hℓ hI) (t 0).2 (t 1).2 key
  have qfin : 200000000 * Q ^ 17 ≤ logs (200000000 * N ^ 17 + 17 * N) g := by
    exact_mod_cast mul_logs_pow_le N 200000000 17 hg01
  have e : ε ^ 4 * K⁻¹ + ε ^ 5 * K = ε ^ 4 * K⁻¹ + ε ^ 4 * (ε * K) := by ring
  rw [e]
  refine le_trans (le_of_eq ?_) (fin.trans (mul_le_mul_of_nonneg_right qfin (by positivity)))
  congr 1
  rw [div_eq_mul_inv]
  ring

end PlanarDrift
