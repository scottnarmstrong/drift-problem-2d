module

public import PlanarDrift.Proofs.Flow.Bonds.MeanBond
public import PlanarDrift.Proofs.Flow.Bonds.MeanSum
public import PlanarDrift.Proofs.Flow.CouplingB.LongBond
public import PlanarDrift.Proofs.Flow.Diffusivity.Bounds
public import PlanarDrift.Proofs.Flow.FourAlternating.Slopes
public import PlanarDrift.Proofs.Flow.FourAlternating.Terms
public import PlanarDrift.Proofs.Flow.FreeSum.FreeSum
public import PlanarDrift.Proofs.Flow.LatticeCube.LatticeCube
public import PlanarDrift.Proofs.Flow.MeanDot.Main
public import PlanarDrift.Proofs.Flow.Space.MeanCorrection

/-! `Flow.FourAlternating.Stmt` (Step 5 of Proposition 7.11, §7.6): the pairing `ABAB`, the
main term of the proposition. -/

public section

open MeasureTheory Set
open PlanarDrift.FlowBonds (weight_le_one)
open PlanarDrift.FlowCoup (exists_integral)

namespace PlanarDrift

namespace FourAlt

open CouplingB FlowDiff

theorem level_mono {G G' K : ℝ} {ℓ : ℕ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    {T : LocalSpace ℓ →L[ℝ] SourceSpace} (h : Level G K ℓ Rm T) (hG : G ≤ G') :
    Level G' K ℓ Rm T where
  one_le := h.one_le.trans hG
  length := h.length
  three_le := h.three_le
  side := h.side.trans hG
  bond := ⟨fun x => (h.bond.norm_le x).trans
      (mul_le_mul_of_nonneg_right hG (weight_nonneg _ _ _ _)),
    fun x u => (h.bond.osc_le x u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hG (weight_nonneg _ _ _ _)) (norm_nonneg u))⟩
  psi u := (h.psi u).trans (by gcongr)
  psi_moment i u := (h.psi_moment i u).trans (by gcongr)
  linear i := (h.linear i).trans hG
  square := h.square.trans hG

theorem levels_mono {G G' ε K K' : ℝ} {ℓ : ℕ}
    {Rm Rm' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
    (h : Levels G ε K K' ℓ Rm Rm' T) (hG : G ≤ G') (hε : 0 ≤ ε) :
    Levels G' ε K K' ℓ Rm Rm' T where
  fst := level_mono h.fst hG
  snd := level_mono h.snd hG
  bond x u := (h.bond x u).trans (by gcongr)
  psi u := (h.psi u).trans (by gcongr)
  psi_moment i u := (h.psi_moment i u).trans (by gcongr)
  linear i := (h.linear i).trans (by gcongr)
  square := h.square.trans (by gcongr)

/-- The arithmetic of the constants: `x` stands for `g^{49/100} K`, `k` for `K⁻¹`. -/
theorem final_bound {Q ε x k l A C₀ n U₀ E Z q T X : ℝ} (hQ : 3 ≤ Q) (hε : 0 ≤ ε)
    (hx : 0 ≤ x) (hk : 0 ≤ k) (hl : 0 ≤ l) (hlQ : l ≤ Q) (hA : 0 ≤ A) (hAQ : A ≤ Q * ε)
    (hC : 0 ≤ C₀) (hCQ : C₀ ≤ Q) (hn : 0 ≤ n) (hnQ : n ≤ Q)
    (hU0 : 0 ≤ U₀) (hU : U₀ ≤ C₀ * l ^ 2 * (9 * (2 * x) + 33 * k)) (hEQ : E ≤ 7 * Q)
    (hZ : |Z| ≤ (2 * l + 1) ^ 2 * (n * (2 * A * (2 * l))) ^ 2) (h0 : |T + q| ≤ E * k)
    (hX : |X - 4 * Z ^ 2 * T| ≤
      5 * ((2 * l + 1) ^ 4 * (3840 * (2 * A) ^ 4 * Q ^ 6 * U₀))) :
    |X + 4 * Z ^ 2 * q| ≤ 900000000 * Q ^ 17 * (ε ^ 4 * k + ε ^ 4 * x) := by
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
  have x1 : |X - 4 * Z ^ 2 * T| ≤ 821145600 * Q ^ 17 * (ε ^ 4 * k + ε ^ 4 * x) := by
    calc _ ≤ 5 * ((3 * Q) ^ 4 * (3840 * (2 * (Q * ε)) ^ 4 * Q ^ 6 * (33 * Q ^ 3 * (k + x)))) :=
          hX.trans (by gcongr)
      _ = _ := by ring
  have m1 : |4 * Z ^ 2 * (T + q)| ≤ 580608 * Q ^ 17 * (ε ^ 4 * k) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 4 * (20736 * Q ^ 16 * ε ^ 4) * (7 * Q * k) := by
          gcongr
          exact h0.trans (by gcongr)
      _ = _ := by ring
  have e : X + 4 * Z ^ 2 * q = (X - 4 * Z ^ 2 * T) + 4 * Z ^ 2 * (T + q) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add x1 m1).trans ?_)
  have y1 : 0 ≤ Q ^ 17 * (ε ^ 4 * k) := by positivity
  have y2 : 0 ≤ Q ^ 17 * (ε ^ 4 * x) := by positivity
  linarith

end FourAlt

open CouplingB FlowDiff FourAlt in
/-- `ABAB`, §7.6. -/
theorem Flow.FourAlternating.proof : Flow.FourAlternating.Stmt := by
  have hM := Flow.MeanBond.proof
  have hDot := Flow.MeanDot.proof
  have hS := Flow.MeanSum.proof_of Flow.FreeSum.proof
  have hL := Flow.LongBond.proof_of hM hDot
  have hMC := Flow.MeanCorrection.proof
  intro L
  obtain ⟨I, hI⟩ := exists_integral
  obtain ⟨C₁, g₁, hg₁, h1⟩ := exists_oscApprox hL hM hDot hI L
  obtain ⟨C₂, g₂, hg₂, h2⟩ := exists_mean_approx hS hI L
  obtain ⟨C₃, hC₃, h3⟩ := exists_error_sum
  obtain ⟨C₄, hC₄, h4⟩ := exists_cube_sum
  obtain ⟨C₅, h5⟩ := Flow.LatticeCube.proof
  obtain ⟨C₆, g₆, hg₆, h6⟩ := exists_levels hM hDot hS L
  obtain ⟨C₇, g₇, hg₇, h7⟩ := hS L
  obtain ⟨N, hN⟩ := exists_constant L (C₁ + C₂ + C₆ + C₇ + L + (C₅ * L ^ C₅ + C₅ * L)) (C₃ + C₄)
    ‖I‖
  refine ⟨900000000 * N ^ 17 + 17 * N, min (min g₁ g₂) (min g₆ g₇), by positivity,
    fun g σ K K' A ℓ R R' D μ _ Q₀ hg hT hμ hD => ?_⟩
  obtain ⟨hQ3, q0, q3, q5, q6, -⟩ := hN g σ K K' A ℓ R R' hT
  have hr := hT.range
  have hg01 := hr.g_mem
  have g1 := hg.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g2 := hg.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g6 := hg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have g7 := hg.trans ((min_le_right _ _).trans (min_le_right _ _))
  set Q := logs N g with hQ
  obtain ⟨hε0', hε1⟩ := eps_mem hg01
  set ε := g ^ (49 / 100 : ℝ) with hε
  have hε0 : 0 ≤ ε := hε0'.le
  have hQ0 : 0 ≤ Q := by linarith
  have hℓ : 1 ≤ ℓ := by have := hr.three_le; omega
  have hK := hr.length_mem.1
  have hK0 : 0 < K := by linarith
  have hK' := hT.range'.length_mem.1
  have hTm : IsMeanCorrection ℓ A (∫ b, D b ∂μ) := (hMC μ Q₀ hμ ℓ A D hℓ hD).1.2
  have hc := centred_of hMC hμ hℓ hD
  have up : ∀ {C : ℕ}, C ≤ C₁ + C₂ + C₆ + C₇ + L + (C₅ * L ^ C₅ + C₅ * L) → logs C g ≤ Q :=
    fun h => (logs_mono hg01 h).trans q0
  have h5Q : C₅ * (ℓ : ℝ) ^ C₅ ≤ Q := by
    calc C₅ * (ℓ : ℝ) ^ C₅ ≤ C₅ * logs L g ^ C₅ := by gcongr; exact hr.side_le
      _ ≤ logs (C₅ * L ^ C₅ + C₅ * L) g := mul_logs_pow_le L C₅ C₅ hg01
      _ ≤ _ := up (by omega)
  -- the approximations
  obtain ⟨⟨ψ, ψ', hψ, hψ', aψ⟩, -⟩ := h2 g σ K K' A ℓ R R' _ g2 hT hTm
  have aβ := h1 g σ K K' A ℓ R R' _ g1 hT hTm
  have lv := levels_mono (h6 g σ K K' A ℓ R R' _ g6 hT hTm) (up (by omega)) hε0
  have hTT : IsTwoLengths L g σ K' K' ℓ A R' R' :=
    ⟨hT.range', hT.range', le_rfl, by linarith, hT.free', hT.free'⟩
  have l1 := (h7 g σ K K' A ℓ R R' _ _ _ g7 hT hTm rfl rfl).2.2.2
  have l2 := (h7 g σ K' K' A ℓ R' R' _ _ _ g7 hTT hTm rfl rfl).2.2.2
  have up7 : logs C₇ g * ε ≤ 2 * (Q * ε) := by
    have := mul_le_mul_of_nonneg_right (up (C := C₇) (by omega)) hε0
    have : 0 ≤ Q * ε := by positivity
    linarith
  have hδ : ∀ s, 0 ≤ relErr (2 * (ε * K)) ℓ s := fun s => relErr_nonneg (by positivity) ℓ s
  have hw : ∀ s, 0 ≤ Bg.weight 1 (1 / 10) (K' + ℓ) s := fun s => weight_nonneg _ _ _ _
  obtain ⟨w1, w2, w3⟩ := h3 K K' (2 * (ε * K)) ℓ hK hT.le hT.le_two hℓ (by positivity)
  have key := pairing_sub hμ hD hc hI lv hε0 hε1
    (fun i => (l1 i).1.trans up7) (fun i => (l2 i).1.trans up7) hψ hψ'
    (fun s => (aψ s).mono (up (by omega)) (hδ s) (rate_nonneg K s))
    (t := fun s j => (1 - (K ^ 2)⁻¹) * farSlope σ K ℓ j s)
    (t' := fun s j => (1 - (K' ^ 2)⁻¹) * farSlope σ K' ℓ j s) hw
    (fun s => by
      rw [← weight_zero_eq]
      exact weight_le_one (a := 0) (by norm_num) (by positivity) s) w1 w2
    (fun s x c hx => by
      have h8 := (aβ s x c hx).mono
        (mul_nonneg (logs_nonneg hg01.1 hg01.2.le) (hw s))
        (mul_le_mul_of_nonneg_right (up (by omega)) (hw s)) (hδ s) le_rfl (rate_nonneg K s)
      have e7 : ∀ γ k : ℝ, (fun j => c * (γ * farSlope σ k ℓ j s)) =
          fun j => γ * (c * farSlope σ k ℓ j s) := fun γ k => funext fun j => mul_left_comm _ _ _
      rw [e7, e7]
      exact h8)
  -- the sum of the cubes
  obtain ⟨s1, t1⟩ := h5 σ K K' ℓ hr.sigma_mem hK hT.le hT.le_two hℓ
  have s2 := (h5 σ K' K' ℓ hr.sigma_mem hK' le_rfl (by linarith) hℓ).1
  have t := cube_sum_sub hK hT.le hC₄ s1 s2 (h4 σ K ℓ hr.sigma_mem hK hℓ)
    (h4 σ K' ℓ hr.sigma_mem hK' hℓ) t1
  simp only [quadForm_slopes, ← mul_sub] at key
  rw [tsum_mul_left] at key
  have fin := final_bound (x := ε * K) (k := K⁻¹) hQ3 hε0 (by positivity) (by positivity)
    (Nat.cast_nonneg ℓ) q6 hr.size_nonneg
    (hr.size_le.trans (mul_le_mul_of_nonneg_right (up (by omega)) hε0)) hC₃ (by linarith)
    (norm_nonneg I) q5 (tsum_nonneg fun s => mul_nonneg (mul_nonneg (sq_nonneg _) (hδ s))
      (rate_nonneg K s)) w3 (E := C₅ * (ℓ : ℝ) ^ C₅ + 6 * C₄) (by linarith)
    (abs_leadingStrength_le hc hℓ hI) t key
  have qfin : 900000000 * Q ^ 17 ≤ logs (900000000 * N ^ 17 + 17 * N) g := by
    exact_mod_cast mul_logs_pow_le N 900000000 17 hg01
  have e : ε ^ 4 * K⁻¹ + ε ^ 5 * K = ε ^ 4 * K⁻¹ + ε ^ 4 * (ε * K) := by ring
  rw [e]
  refine le_trans (le_of_eq ?_) (fin.trans (mul_le_mul_of_nonneg_right qfin (by positivity)))
  congr 1
  simp only [lawBond]
  rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv, mul_inv]
  ring

end PlanarDrift
