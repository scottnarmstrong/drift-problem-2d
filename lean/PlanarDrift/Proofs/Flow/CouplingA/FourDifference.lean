module

public import PlanarDrift.Proofs.Flow.CouplingA.Orders

/-! `Flow.FourDifference.Stmt`, Step 3 of Proposition 7.10 (§7.6): for four corrections only the
pairings contribute to the difference between `K'` and `K`, up to `Λ ε⁴ K⁻²`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowCoup

variable {N e t K K' : ℝ} {ℓ : ℕ} {A : ℝ} {Rm Rm' : Bond ℓ} {h h' : LocalSpace ℓ}
  {D : Drift → Op ℓ} {μ : Measure Drift} {Ψ Ψ' I : SourceSpace →L[ℝ] ℝ}

/-- The sums of the covariances and of the expectations for the pairings converge absolutely. -/
theorem summable_terms [IsProbabilityMeasure μ] (HC : Flow.ClusterSum.Stmt)
    (H : Flow.ChainBound.Stmt) (HI : Flow.Isolated.Stmt) (hc : IsCor μ ℓ A D) {Q : ℝ}
    (hμ : IsDriftLaw μ Q) (hD : IsCorrection ℓ A D) (hℓ : 1 ≤ ℓ) (hK : 1 ≤ K) (hN : 0 ≤ N)
    (hb : ∀ x u, (Rm x u).osc ≤ N * Bg.weight 1 (1 / 10) (K + ℓ) x * ‖u‖) {m m' : ℕ}
    (hm : m + m' = 2) (Ψ : SourceSpace →L[ℝ] ℝ) (h : LocalSpace ℓ) :
    Summable (covQ μ D (cfg m m' Ψ Rm h)) ∧ ∀ c, IsPairing c →
      Summable (pairQ μ D c (cfg m m' Ψ Rm h)) := by
  obtain ⟨C, hC⟩ := absLe_cluster HC (κ := 1 / 10) (by norm_num) m m'
  have hA := hc.nonneg
  have h0 (x : Fin 2 → ℤ) := mul_nonneg hN (weight_nonneg 1 (1 / 10) (K + ℓ) x)
  have h1 := osc_nonneg h
  have hw (n : ℕ) (z : Fin (n + 1) → Fin 2 → ℤ) :
      0 ≤ bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) z :=
    Finset.prod_nonneg fun j _ => weight_nonneg _ _ _ _
  constructor
  · refine (hC ℓ K (2 * (2 * A) ^ (m + m' + 2) * N ^ (m + m') * (‖Ψ‖ * h.osc * ‖Ψ‖ * h.osc)) _ hK hℓ
      (by positivity) (fun p hp => covQ_eq_zero HI hμ hℓ hD _ p (not_and_or.1 hp))
      fun p => ?_).summable
    refine (abs_covQ_le H hc (cfg m m' Ψ Rm h) p _ _ (fun j u => hb _ u) (fun j => h0 _)
      (fun j u => hb _ u) (fun j => h0 _) le_rfl le_rfl le_rfl le_rfl).trans (le_of_eq ?_)
    rw [prod_bond, prod_bond, pow_add N]
    ring
  · intro c hcp
    refine (hC ℓ K ((2 * A) ^ (m + m' + 2) * N ^ (m + m') * (‖Ψ‖ * h.osc * ‖Ψ‖ * h.osc)) _ hK hℓ
      (by positivity) (fun p hp => pairQ_eq_zero H hc hm hcp _ p hp) fun p => ?_).summable
    refine (abs_pairE_le (c := c) (k := cfg m m' Ψ Rm h) H hc _ _ (fun j u => hb _ u)
      (fun j => h0 _) (fun j u => hb _ u) (fun j => h0 _) le_rfl le_rfl le_rfl le_rfl).trans
      (le_of_eq ?_)
    rw [prod_bond, prod_bond, pow_add N]
    ring

/-- `pairingTerm` as a sum of `pairQ`. -/
theorem pairQ_eq [IsProbabilityMeasure μ] (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D)
    (hΨ : ∀ u, Ψ u = meanFunctional K Rm u) {m m' : ℕ}
    (c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool) (p : Pos m m') :
    ∫ b, ∫ b', meanFunctional K Rm (chainAt (pairedAt μ D b b' (c ∘ Sum.inl)) (fun _ => Rm)
        (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ) h) *
      meanFunctional K Rm (chainAt (pairedAt μ D b b' (c ∘ Sum.inr)) (fun _ => Rm) p.2 h) ∂μ ∂μ =
    pairQ μ D c (cfg m m' Ψ Rm h) p := by
  simp only [← hΨ]
  exact (pairE_eq (c := c) (k := cfg m m' Ψ Rm h) (z := p.fst) (z' := p.2) H hc).symm

theorem pairingTerm_eq [IsProbabilityMeasure μ] (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D)
    (hΨ : ∀ u, Ψ u = meanFunctional K Rm u) {m m' : ℕ}
    (c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool) : pairingTerm μ K Rm D c =
      ∑' p, pairQ μ D c (cfg m m' Ψ Rm (linearHat K Rm (∫ d, D d ∂μ) 0)) p :=
  tsum_congr fun p => pairQ_eq H hc hΨ c p

/-- `u.s7.four`, first part, from the statements on the bonds and on the clusters. -/
theorem _root_.PlanarDrift.Flow.FourDifference.proof_of (H1 : Flow.MeanBond.Stmt)
    (H2 : Flow.MeanDot.Stmt) (H3 : Flow.MeanSum.Stmt) (H4 : Flow.MeanCorrection.Stmt)
    (H : Flow.ChainBound.Stmt) (HI : Flow.Isolated.Stmt) (HC : Flow.ClusterSum.Stmt)
    (HF : Flow.FourPairs.Stmt) : Flow.FourDifference.Stmt := by
  classical
  intro L
  obtain ⟨C₀, g₀, hg₀, hE⟩ := exists_env H1 H2 H3 H4 L
  obtain ⟨c₀, hS⟩ := sizeLe_restQ HF H
  have lN := LogBd.logs C₀
  obtain ⟨C, hC⟩ : LogBd fun g => 6 * (c₀ * logs C₀ g ^ c₀ * logs C₀ g ^ 4 * logs C₀ g ^ 2 *
      (logs C₀ g * logs C₀ g * logs C₀ g * logs C₀ g)) :=
    (LogBd.const (by norm_num)).mul (((((LogBd.const (Nat.cast_nonneg _)).mul (lN.pow _)).mul
      (lN.pow 4)).mul (lN.pow 2)).mul (((lN.mul lN).mul lN).mul lN))
  refine ⟨C, g₀, hg₀, fun g σ K K' A ℓ R R' D μ _ Q hg hr hμ hD m m' hm => ?_⟩
  obtain ⟨Ψ, Ψ', I, E⟩ := hE g σ K K' A ℓ R R' D μ Q hg hr hμ hD
  have hN := E.N_pos
  have he := E.e_pos
  have ht := E.t_pos
  have hA := E.cor.nonneg
  have hA' := E.size_le
  have hℓ := E.side_le
  obtain ⟨s1, s2⟩ := summable_terms HC H HI E.cor hμ hD E.one_le_side E.one_le_K hN.le E.bond hm Ψ
    (linearHat K (lawBond μ K R D) (∫ b, D b ∂μ) 0)
  obtain ⟨s1', s2'⟩ := summable_terms HC H HI E.cor hμ hD E.one_le_side (E.one_le_K.trans hr.le)
    hN.le E.bond' hm Ψ' (linearHat K' (lawBond μ K' R' D) (∫ b, D b ∂μ) 0)
  refine ⟨fun c hcp => (s2 c hcp).congr fun p => (pairQ_eq H E.cor E.Ψ_eq c p).symm, ?_⟩
  have rest {k : Cfg ℓ m m'} (h1 : Summable (covQ μ D k))
      (h2 : ∀ c, IsPairing c → Summable (pairQ μ D c k)) :
      ∑' p, restQ μ D k p = ∑' p, covQ μ D k p - ∑ c with IsPairing c, ∑' p, pairQ μ D c k p := by
    have h3 : ∀ c ∈ Finset.univ.filter fun c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool => IsPairing c,
        Summable (pairQ μ D c k) := fun c hc => h2 c (Finset.mem_filter.1 hc).2
    rw [← Summable.tsum_finsetSum h3, ← h1.tsum_sub (summable_sum h3)]
    refine tsum_congr fun p => ?_
    unfold restQ
    congr!
  have hN0 (n : ℕ) (j : Fin n) : 0 ≤ (fun _ => logs C₀ g : Fin n → ℝ) j := hN.le
  have S := hS m m' hm μ Q hμ ℓ A D E.one_le_side hD E.cor
  have A1 := S _ _ _ _ _ _ _ hN hN hN hN (hN0 m) (hN0 m') (E.cfgLe m m')
  have A2 := S _ _ _ _ _ _ _ hN hN hN hN (hN0 m) (hN0 m') (E.cfgLe' hr.le m m')
  have dΨ := E.sub_Ψ.trans (show _ ≤ (K ^ 2)⁻¹ * logs C₀ g by
    gcongr; exact mul_le_of_le_one_left ht.le E.e_le)
  have dh := E.sub_h.trans (show _ ≤ (K ^ 2)⁻¹ * logs C₀ g by
    gcongr; exact mul_le_of_le_one_left ht.le E.e_le)
  have B := (absLe_diff (isMulti_restQ (m := m) (m' := m') H E.cor) S hN hN hN hN hN.le ht
    (E.cfgLe m m') (E.cfgLe' hr.le m m') dΨ dh dΨ dh fun _ => E.sub_bond).abs_tsum_le
  rw [A2.summable.tsum_sub A1.summable, rest s1 s2, rest s1' s2'] at B
  rw [finsum_pairing]
  simp only [Env.strengthTerm_eq E.Ψ_eq, Env.strengthTerm_eq E.Ψ_eq', pairingTerm_eq H E.cor E.Ψ_eq,
    pairingTerm_eq H E.cor E.Ψ_eq', Finset.sum_sub_distrib]
  have hmc : (4 + m + m' : ℝ) = 6 := by
    have : (m + m' : ℝ) = 2 := by exact_mod_cast hm
    linarith
  rw [hmc, hm] at B
  have hfin := (hC g hr.range.g_mem).2
  set N := logs C₀ g
  set e := g ^ (49 / 100 : ℝ)
  set t := (K ^ 2)⁻¹
  refine le_trans (le_of_eq (congrArg _ (by ring))) (B.trans ?_)
  calc 6 * (t * (c₀ * (ℓ : ℝ) ^ c₀ * A ^ 4 * N ^ 2 * (N * N * N * N)))
      ≤ 6 * (t * (c₀ * N ^ c₀ * (N * e) ^ 4 * N ^ 2 * (N * N * N * N))) := by gcongr
    _ = 6 * (c₀ * N ^ c₀ * N ^ 4 * N ^ 2 * (N * N * N * N)) * e ^ 4 * t := by ring
    _ ≤ _ := by gcongr

end PlanarDrift.FlowCoup
