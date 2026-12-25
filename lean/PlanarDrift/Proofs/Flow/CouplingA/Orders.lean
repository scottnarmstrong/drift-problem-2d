module

public import PlanarDrift.Proofs.Flow.CouplingA.Env

/-! `Flow.Orders.Stmt`, Step 2 of Proposition 7.10 (§7.6). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowCoup

variable {N e t K K' : ℝ} {ℓ : ℕ} {A : ℝ} {Rm Rm' : Bond ℓ} {h h' : LocalSpace ℓ}
  {D : Drift → Op ℓ} {μ : Measure Drift} {Ψ Ψ' I : SourceSpace →L[ℝ] ℝ}

/-- The configuration with equal functionals, data and bonds in both chains. -/
@[reducible] def cfg (m m' : ℕ) (Ψ : SourceSpace →L[ℝ] ℝ) (R : Bond ℓ) (h : LocalSpace ℓ) :
    Cfg ℓ m m' :=
  ⟨Ψ, fun _ => R, h, Ψ, fun _ => R, h⟩

namespace Env

theorem N_pos (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I) : 0 < N :=
  zero_lt_one.trans_le E.one_le_N

theorem t_pos (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I) : 0 < t := by
  have := E.one_le_K
  rw [E.t_eq]; positivity

theorem weight_le (M : ℝ) (hM : 0 ≤ M) (x : Fin 2 → ℤ) : Bg.weight 1 (1 / 10) M x ≤ 1 := by
  unfold Bg.weight
  have h1 : Real.exp (-(1 / 10 * ‖latticePoint x‖ / M)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; positivity
  rw [pow_one]
  exact div_le_one_of_le₀ (h1.trans (by linarith [norm_nonneg (latticePoint x)])) (by positivity)

theorem short_of {R : Bond ℓ} {M : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hb : ∀ x u, (R x u).osc ≤ N * Bg.weight 1 (1 / 10) M x * ‖u‖) : Short R N := fun x u _ => by
  refine (hb x u).trans ?_
  have := weight_le M hM x
  calc N * Bg.weight 1 (1 / 10) M x * ‖u‖ ≤ N * 1 * ‖u‖ := by gcongr
    _ = _ := by ring

theorem short (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I) : Short Rm N :=
  short_of (by have := E.one_le_K; positivity) E.N_pos.le E.bond

theorem short' (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I) (hK : K ≤ K') : Short Rm' N :=
  short_of (by have := E.one_le_K.trans hK; positivity) E.N_pos.le E.bond'

theorem cfgLe (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I) (m m' : ℕ) :
    CfgLe (cfg m m' Ψ Rm h) N N N N (fun _ => N) fun _ => N :=
  ⟨E.norm_Ψ, E.osc_h, E.norm_Ψ, E.osc_h, fun _ => E.short, fun _ => E.short⟩

theorem cfgLe' (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I) (hK : K ≤ K') (m m' : ℕ) :
    CfgLe (cfg m m' Ψ' Rm' h') N N N N (fun _ => N) fun _ => N :=
  ⟨E.norm_Ψ', E.osc_h', E.norm_Ψ', E.osc_h', fun _ => E.short' hK, fun _ => E.short' hK⟩

/-- `strengthTerm` is the sum of the covariances. -/
theorem strengthTerm_eq (hΨ : ∀ u, Ψ u = meanFunctional K Rm u) (m m' : ℕ) :
    strengthTerm μ K Rm D m m' = ∑' p, covQ μ D (cfg m m' Ψ Rm (linearHat K Rm (∫ b, D b ∂μ) 0)) p
    := by
  unfold strengthTerm chainValue
  simp only [← hΨ]
  rfl

/-- `leadingStrength` is a sum of covariances. -/
theorem leadingStrength_eq (H : Flow.ChainBound.Stmt)
    (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I) (R : Bond ℓ) : leadingStrength μ D =
      ∑' p, covQ μ D (cfg 0 0 I R (LocalSpace.coord ℓ 0)) p := by
  have := E.prob
  let f : Pos 0 0 ≃ (Fin 2 → ℤ) := (Equiv.uniqueProd _ _).trans (Equiv.funUnique (Fin 1) _)
  rw [leadingStrength, ← f.tsum_eq]
  refine tsum_congr fun p => ?_
  have h1 (z : Fin 2 → ℤ) : ∫ b, I (centredAt μ D b z (LocalSpace.coord ℓ 0)) ∂μ = 0 := by
    have h2 := ContinuousLinearMap.integral_comp_comm
      (I.comp (ContinuousLinearMap.apply ℝ SourceSpace (LocalSpace.coord ℓ 0)))
      (Integrable.of_bound (E.cor.meas z).aestronglyMeasurable _
        (.of_forall fun b => (E.cor.bound b z).1) : Integrable (fun b => centredAt μ D b z) μ)
    rw [E.cor.mean z, map_zero] at h2
    exact h2
  have m1 := chain_memLp (m := 0) H E.cor I (fun _ => R) p.fst (LocalSpace.coord ℓ 0) 2
  have m2 := chain_memLp (m := 0) H E.cor I (fun _ => R) p.2 (LocalSpace.coord ℓ 0) 2
  have h3 := covariance_eq_sub m1 m2
  have h4 : ∫ b, I (chainAt (fun _ => centredAt μ D b) (fun _ : Fin 0 => R) p.fst
      (LocalSpace.coord ℓ 0)) ∂μ = 0 := h1 0
  rw [h4, zero_mul, sub_zero] at h3
  refine Eq.trans ?_ h3.symm
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [← E.I_eq]
  rfl

/-- The bound of the operators, `M_n ≤ (5N)⁴ 2 (2N)ⁿ εⁿ`. -/
theorem size_pow (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I) (n : ℕ) :
    (5 * ℓ : ℝ) ^ 4 * (2 * (2 * A) ^ n) ≤ (5 * N) ^ 4 * (2 * (2 * N) ^ n) * e ^ n := by
  have h1 := E.cor.nonneg
  have h2 := E.size_le
  have h3 := E.side_le
  have h4 := E.N_pos
  have hA2 : 0 ≤ 2 * A := mul_nonneg zero_le_two h1
  calc (5 * ℓ : ℝ) ^ 4 * (2 * (2 * A) ^ n) ≤ (5 * N) ^ 4 * (2 * (2 * (N * e)) ^ n) :=
        mul_le_mul (pow_le_pow_left₀ (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left h3 (by norm_num)) 4)
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hA2 (mul_le_mul_of_nonneg_left h2 zero_le_two) n) zero_le_two)
          (mul_nonneg zero_le_two (pow_nonneg hA2 n))
          (pow_nonneg (mul_nonneg (by norm_num) h4.le) 4)
    _ = _ := by rw [show 2 * (N * e) = 2 * N * e by ring, mul_pow (2 * N) e n]; ring

/-- The weighted bound of a covariance. -/
theorem abs_covQ_le (H : Flow.ChainBound.Stmt) (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I)
    {m m' : ℕ} (p : Pos m m') : |covQ μ D (cfg m m' Ψ Rm h) p| ≤
      2 * (2 * A) ^ (m + m' + 2) * N ^ (m + m' + 4) *
        (bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) p.fst *
          bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) p.2) := by
  have := E.prob
  have h0 (x : Fin 2 → ℤ) := mul_nonneg E.N_pos.le (weight_nonneg 1 (1 / 10) (K + ℓ) x)
  refine (FlowCoup.abs_covQ_le H E.cor (cfg m m' Ψ Rm h) p _ _ (fun j u => E.bond _ u)
    (fun j => h0 _) (fun j u => E.bond _ u) (fun j => h0 _) E.norm_Ψ E.osc_h E.norm_Ψ E.osc_h).trans
    (le_of_eq ?_)
  rw [prod_bond, prod_bond, pow_add, pow_add, pow_add N (m + m'), pow_add N]
  ring

end Env

/-! ### Orders -/

/-- The bounds of `Flow.Orders.Stmt` for two and three corrections. -/
theorem small_orders (H : Flow.ChainBound.Stmt) (HI : Flow.Isolated.Stmt)
    (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I) (hK : K ≤ K') {Q : ℝ} (hμ : IsDriftLaw μ Q)
    (hD : IsCorrection ℓ A D) :
    |∑' p, covQ μ D (cfg 0 0 I Rm (LocalSpace.coord ℓ 0)) p| ≤
      (5 * N) ^ 4 * (2 * (2 * N) ^ 2) * (N * N * N * N) * e ^ 2 ∧
    |∑' p, covQ μ D (cfg 0 0 Ψ Rm h) p - ∑' p, covQ μ D (cfg 0 0 I Rm (LocalSpace.coord ℓ 0)) p| ≤
      4 * ((5 * N) ^ 4 * (2 * (2 * N) ^ 2) * (N * N * N * N)) * e ^ 3 ∧
    |∑' p, covQ μ D (cfg 0 0 Ψ' Rm' h') p - ∑' p, covQ μ D (cfg 0 0 Ψ Rm h) p| ≤
      4 * ((5 * N) ^ 4 * (2 * (2 * N) ^ 2) * (N * N * N * N)) * e ^ 3 * t ∧
    ∀ m m' : ℕ, m + m' = 1 →
      |∑' p, covQ μ D (cfg m m' Ψ Rm h) p| ≤
        (5 * N) ^ 4 * (2 * (2 * N) ^ 3) * N * (N * N * N * N) * e ^ 3 ∧
      |∑' p, covQ μ D (cfg m m' Ψ' Rm' h') p - ∑' p, covQ μ D (cfg m m' Ψ Rm h) p| ≤
        5 * ((5 * N) ^ 4 * (2 * (2 * N) ^ 3) * N * (N * N * N * N)) * e ^ 3 * t := by
  have := E.prob
  have hN := E.N_pos
  have he := E.e_pos
  have ht := E.t_pos
  have hN0 (n : ℕ) (j : Fin n) : 0 ≤ (fun _ => N : Fin n → ℝ) j := hN.le
  have S0 := sizeLe_covQ (m := 0) (m' := 0) H HI E.cor hμ E.one_le_side hD (by norm_num)
  have M0 := E.size_pow 2
  have k₀ : CfgLe (cfg 0 0 I Rm (LocalSpace.coord ℓ 0)) N N N N (fun _ => N) fun _ => N :=
    ⟨E.norm_I, E.osc_coord, E.norm_I, E.osc_coord, fun j => j.elim0, fun j => j.elim0⟩
  have hsub {F G : Pos 0 0 → ℝ} (hF : Summable F) (hG : Summable G) :=
    (hF.tsum_sub hG).symm
  have A0 := S0 _ N N N N _ _ hN hN hN hN (hN0 0) (hN0 0) k₀
  have A1 := S0 _ N N N N _ _ hN hN hN hN (hN0 0) (hN0 0) (E.cfgLe 0 0)
  have A2 := S0 _ N N N N _ _ hN hN hN hN (hN0 0) (hN0 0) (E.cfgLe' hK 0 0)
  have B1 := absLe_diff (isMulti_covQ (m := 0) (m' := 0) H E.cor) S0 hN hN hN hN hN.le he k₀
    (E.cfgLe 0 0) E.sub_I E.sub_coord E.sub_I E.sub_coord fun h => absurd h (by norm_num)
  have B2 := absLe_diff (isMulti_covQ (m := 0) (m' := 0) H E.cor) S0 hN hN hN hN hN.le
    (mul_pos he ht) (E.cfgLe 0 0) (E.cfgLe' hK 0 0) E.sub_Ψ E.sub_h E.sub_Ψ E.sub_h
    fun h => absurd h (by norm_num)
  have hN4 : 0 ≤ N * N * N * N := mul_nonneg (mul_nonneg (mul_nonneg hN.le hN.le) hN.le) hN.le
  refine ⟨?_, ?_, ?_, fun m m' hm => ?_⟩
  · refine A0.abs_tsum_le.trans ?_
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    refine (mul_le_mul_of_nonneg_right M0 (by positivity)).trans (le_of_eq (by ring))
  · rw [← A1.summable.tsum_sub A0.summable]
    refine B1.abs_tsum_le.trans ?_
    calc _ = 4 * (e * ((5 * ℓ : ℝ) ^ 4 * (2 * (2 * A) ^ 2) * (N * N * N * N))) := by
          simp
      _ ≤ 4 * (e * ((5 * N) ^ 4 * (2 * (2 * N) ^ 2) * e ^ 2 * (N * N * N * N))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right M0 hN4) he.le) zero_le_four
      _ = _ := by ring
  · rw [← A2.summable.tsum_sub A1.summable]
    refine B2.abs_tsum_le.trans ?_
    calc _ = 4 * (e * t * ((5 * ℓ : ℝ) ^ 4 * (2 * (2 * A) ^ 2) * (N * N * N * N))) := by
          simp
      _ ≤ 4 * (e * t * ((5 * N) ^ 4 * (2 * (2 * N) ^ 2) * e ^ 2 * (N * N * N * N))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right M0 hN4) (mul_nonneg he.le ht.le)) zero_le_four
      _ = _ := by ring
  · have S1 := sizeLe_covQ (m := m) (m' := m') H HI E.cor hμ E.one_le_side hD hm.le
    have M1 := E.size_pow 3
    have A3 := S1 _ N N N N _ _ hN hN hN hN (hN0 m) (hN0 m') (E.cfgLe m m')
    have A4 := S1 _ N N N N _ _ hN hN hN hN (hN0 m) (hN0 m') (E.cfgLe' hK m m')
    have dΨ : ‖Ψ' - Ψ‖ ≤ t * N := E.sub_Ψ.trans (by
      gcongr; exact mul_le_of_le_one_left ht.le E.e_le)
    have dh : (h' - h).osc ≤ t * N := E.sub_h.trans (by
      gcongr; exact mul_le_of_le_one_left ht.le E.e_le)
    have B3 := absLe_diff (isMulti_covQ (m := m) (m' := m') H E.cor) S1 hN hN hN hN hN.le ht
      (E.cfgLe m m') (E.cfgLe' hK m m') dΨ dh dΨ dh fun _ => E.sub_bond
    have pw : (∏ _j : Fin m, N) * ∏ _j : Fin m', N = N := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_add, hm, pow_one]
    have hm3 : m + m' + 2 = 3 := by omega
    have hmc : (4 + m + m' : ℝ) = 5 := by
      have : (m + m' : ℝ) = 1 := by exact_mod_cast hm
      linarith
    have M2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right M1 hN.le) hN4
    constructor
    · refine A3.abs_tsum_le.trans ?_
      rw [pw, hm3]
      calc _ ≤ (5 * N) ^ 4 * (2 * (2 * N) ^ 3) * e ^ 3 * N * (N * N * N * N) := M2
        _ = _ := by ring
    · rw [← A4.summable.tsum_sub A3.summable]
      refine B3.abs_tsum_le.trans ?_
      rw [hmc, hm3, hm, pow_one]
      calc _ ≤ 5 * (t * ((5 * N) ^ 4 * (2 * (2 * N) ^ 3) * e ^ 3 * N * (N * N * N * N))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left M2 ht.le) (by norm_num)
        _ = _ := by ring

/-- `u.s7.orders`, from the statements on the bonds and on the clusters. -/
theorem _root_.PlanarDrift.Flow.Orders.proof_of (H1 : Flow.MeanBond.Stmt) (H2 : Flow.MeanDot.Stmt)
    (H3 : Flow.MeanSum.Stmt) (H4 : Flow.MeanCorrection.Stmt) (H : Flow.ChainBound.Stmt)
    (HI : Flow.Isolated.Stmt) (HC : Flow.ClusterSum.Stmt) (HA : Flow.ClusterAll.Stmt) :
    Flow.Orders.Stmt := by
  intro L
  obtain ⟨C₀, g₀, hg₀, hE⟩ := exists_env H1 H2 H3 H4 L
  choose c hc using fun q : ℕ × ℕ => absLe_cluster HC (κ := 1 / 10) (by norm_num) q.1 q.2
  obtain ⟨a, ha⟩ := absLe_all HA (κ := 1 / 10) (by norm_num)
  have lN := LogBd.logs C₀
  have l2 := LogBd.const (a := 2) zero_le_two
  have l5 := LogBd.const (a := 5) (by norm_num)
  have hG (n : ℕ) : LogBd fun g => (5 * logs C₀ g) ^ 4 * (2 * (2 * logs C₀ g) ^ n) :=
    ((l5.mul lN).pow 4).mul (l2.mul ((l2.mul lN).pow n))
  have hN4 : LogBd fun g => logs C₀ g * logs C₀ g * logs C₀ g * logs C₀ g :=
    ((lN.mul lN).mul lN).mul lN
  have hF1 : LogBd fun g => 5 * ((5 * logs C₀ g) ^ 4 * (2 * (2 * logs C₀ g) ^ 2) *
      (logs C₀ g * logs C₀ g * logs C₀ g * logs C₀ g)) := l5.mul ((hG 2).mul hN4)
  have hF2 : LogBd fun g => 5 * ((5 * logs C₀ g) ^ 4 * (2 * (2 * logs C₀ g) ^ 3) * logs C₀ g *
      (logs C₀ g * logs C₀ g * logs C₀ g * logs C₀ g)) := l5.mul (((hG 3).mul lN).mul hN4)
  have hF3 : LogBd fun g => ∑ q ∈ Finset.range 38 ×ˢ Finset.range 38,
      2 * (2 * logs C₀ g) ^ (q.1 + q.2 + 2) * logs C₀ g ^ (q.1 + q.2 + 4) *
        (c q * logs C₀ g ^ c q) :=
    LogBd.sum _ fun q _ => ((l2.mul ((l2.mul lN).pow _)).mul (lN.pow _)).mul
      ((LogBd.const (Nat.cast_nonneg _)).mul (lN.pow _))
  have hF4 : LogBd fun g => 4 * logs C₀ g ^ 4 * (a * logs C₀ g ^ a) :=
    ((LogBd.const (by norm_num)).mul (lN.pow 4)).mul
      ((LogBd.const (Nat.cast_nonneg _)).mul (lN.pow _))
  obtain ⟨C, hC⟩ := ((hF1.add hF2).add hF3).add hF4
  refine ⟨C, g₀, hg₀, fun g σ K K' A ℓ R R' D μ _ Q hg hr hμ hD => ?_⟩
  obtain ⟨Ψ, Ψ', I, E⟩ := hE g σ K K' A ℓ R R' D μ Q hg hr hμ hD
  have hg0 := hr.range.g_mem
  have bC := (hC g hg0).2
  obtain ⟨C₁, hC₁⟩ := hF1
  obtain ⟨C₂, hC₂⟩ := hF2
  obtain ⟨C₃, hC₃⟩ := hF3
  obtain ⟨C₄, hC₄⟩ := hF4
  have p1 := (hC₁ g hg0).1
  have p2 := (hC₂ g hg0).1
  have p3 := (hC₃ g hg0).1
  have p4 := (hC₄ g hg0).1
  have hN := E.N_pos
  have hN1 := E.one_le_N
  have he := E.e_pos
  have hA := E.cor.nonneg
  have hℓ := E.side_le
  have hK1 := E.one_le_K
  have hK0 : 0 < K := one_pos.trans_le hK1
  have q3 := ((le_add_of_nonneg_left (add_nonneg p1 p2)).trans (le_add_of_nonneg_right p4)).trans bC
  have hfront (n k : ℕ) : 0 ≤ 2 * (2 * A) ^ n * logs C₀ g ^ k :=
    mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (mul_nonneg zero_le_two hA) n))
      (pow_nonneg hN.le k)
  have hpow (C k : ℕ) : 0 ≤ (C : ℝ) * (ℓ : ℝ) ^ k :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  -- the factors `(2A)^n` of the bounds for the clusters
  have size (n k : ℕ) (Z Z' : ℝ) (hZ : 0 ≤ Z) (hZZ : Z ≤ Z') :
      2 * (2 * A) ^ n * logs C₀ g ^ k * Z ≤
        2 * (2 * (logs C₀ g * g ^ (49 / 100 : ℝ))) ^ n * logs C₀ g ^ k * Z' := by
    have hA2 : 0 ≤ 2 * A := mul_nonneg zero_le_two hA
    have hAe : 2 * A ≤ 2 * (logs C₀ g * g ^ (49 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left E.size_le zero_le_two
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA2 hAe n) zero_le_two) (pow_nonneg hN.le k))
      hZZ hZ (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (hA2.trans hAe) n))
        (pow_nonneg hN.le k))
  have cl (m m' : ℕ) (hm : m ∈ Finset.range 38) (hm' : m' ∈ Finset.range 38) :
      |∑' p, covQ μ D (cfg m m' Ψ (lawBond μ K R D)
        (linearHat K (lawBond μ K R D) (∫ b, D b ∂μ) 0)) p| ≤
        logs C g * ((g ^ (49 / 100 : ℝ)) ^ (m + m' + 2) * K ^ ((m + m') / 2)) := by
    have h1 := (hc (m, m') ℓ K _ _ hK1 E.one_le_side (hfront _ _)
      (fun p hp => covQ_eq_zero HI hμ E.one_le_side hD _ p (not_and_or.1 hp))
      (fun p => E.abs_covQ_le H p)).abs_tsum_le
    refine h1.trans ?_
    have h2 := Finset.single_le_sum (f := fun q : ℕ × ℕ => 2 * (2 * logs C₀ g) ^ (q.1 + q.2 + 2) *
      logs C₀ g ^ (q.1 + q.2 + 4) * (c q * logs C₀ g ^ c q)) (fun q _ => by positivity)
      (Finset.mk_mem_product hm hm')
    set N := logs C₀ g
    set e := g ^ (49 / 100 : ℝ)
    simp only at h2
    have hZ : (c (m, m') : ℝ) * (ℓ : ℝ) ^ c (m, m') * K ^ ((m + m') / 2) ≤
        c (m, m') * N ^ c (m, m') * K ^ ((m + m') / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ _) (Nat.cast_nonneg _)) (pow_nonneg hK0.le _)
    calc 2 * (2 * A) ^ (m + m' + 2) * N ^ (m + m' + 4) *
          (c (m, m') * (ℓ : ℝ) ^ c (m, m') * K ^ ((m + m') / 2))
        ≤ 2 * (2 * (N * e)) ^ (m + m' + 2) * N ^ (m + m' + 4) *
          (c (m, m') * N ^ c (m, m') * K ^ ((m + m') / 2)) :=
          size _ _ _ _ (mul_nonneg (hpow _ _) (pow_nonneg hK0.le _)) hZ
      _ = 2 * (2 * N) ^ (m + m' + 2) * N ^ (m + m' + 4) * (c (m, m') * N ^ c (m, m')) *
          (e ^ (m + m' + 2) * K ^ ((m + m') / 2)) := by
          rw [show 2 * (N * e) = 2 * N * e by ring, mul_pow (2 * N) e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h2.trans q3)
          (mul_nonneg (pow_nonneg he.le _) (pow_nonneg hK0.le _))
  obtain ⟨O1, O2, O3, O4⟩ := small_orders H HI E hr.le hμ hD
  rw [E.leadingStrength_eq H (lawBond μ K R D)]
  simp only [Env.strengthTerm_eq E.Ψ_eq, Env.strengthTerm_eq E.Ψ_eq']
  set N := logs C₀ g with hNdef
  set e := g ^ (49 / 100 : ℝ) with hedef
  refine ⟨O1.trans ?_, ⟨O2.trans ?_, O3.trans ?_⟩, fun m m' hm => ⟨((O4 m m' hm).1).trans ?_,
    ((O4 m m' hm).2).trans ?_⟩, fun m m' hm => ?_, fun m m' => ⟨?_, fun h3 h38 => ?_⟩⟩
  · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg he.le _)
    linarith only [bC, p1, p2, p3, p4]
  · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg he.le _)
    linarith only [bC, p1, p2, p3, p4]
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg he.le _))
      E.t_pos.le
    linarith only [bC, p1, p2, p3, p4]
  · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg he.le _)
    linarith only [bC, p1, p2, p3, p4]
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg he.le _))
      E.t_pos.le
    linarith only [bC, p1, p2, p3, p4]
  · have h1 := cl m m' (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega))
    rw [hm] at h1
    norm_num at h1
    linarith only [h1, bC, p1, p2, p3, p4]
  · have h1 := (ha m m' ℓ K _ _ hK1 E.one_le_side (hfront _ _)
      (fun p hp => covQ_eq_zero HI hμ E.one_le_side hD _ p (Or.inr hp))
      (fun p => E.abs_covQ_le H p)).abs_tsum_le
    refine h1.trans ?_
    have h2 : 2 * N ^ 2 ≤ (2 * N ^ 2) ^ (m + m' + 2) :=
      le_self_pow₀ (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hN1)) (by omega)
    have hℓa : (a : ℝ) * (ℓ : ℝ) ^ a * K ≤ a * N ^ a * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ _) (Nat.cast_nonneg _)) hK0.le
    have hℓa0 : 0 ≤ (a : ℝ) * (ℓ : ℝ) ^ a * K := mul_nonneg (hpow _ _) hK0.le
    have hNe : 0 ≤ N * e := mul_nonneg hN.le he.le
    have hX : 0 ≤ 2 * (N * e) * N * (a * N ^ a * K) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hNe) hN.le) (hℓa0.trans hℓa)
    have q4 : 4 * N ^ 4 * (a * N ^ a) ≤ logs C g := by
      refine le_trans ?_ bC
      linarith only [p1, p2, p3]
    calc 2 * (2 * A) ^ (m + m' + 2) * N ^ (m + m' + 4) * (a * (ℓ : ℝ) ^ a * K) ^ (m + m' + 2)
        ≤ 2 * (2 * (N * e)) ^ (m + m' + 2) * N ^ (m + m' + 4) *
          (a * N ^ a * K) ^ (m + m' + 2) :=
          size _ _ _ _ (pow_nonneg hℓa0 _) (pow_le_pow_left₀ hℓa0 hℓa _)
      _ = 2 * N ^ 2 * (2 * (N * e) * N * (a * N ^ a * K)) ^ (m + m' + 2) := by
          rw [mul_pow (2 * (N * e) * N), mul_pow (2 * (N * e))]
          ring
      _ ≤ (2 * N ^ 2) ^ (m + m' + 2) * (2 * (N * e) * N * (a * N ^ a * K)) ^ (m + m' + 2) :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hX _)
      _ = (4 * N ^ 4 * (a * N ^ a) * e * K) ^ (m + m' + 2) := by rw [← mul_pow]; ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (mul_nonneg
            (mul_nonneg (by norm_num) (pow_nonneg hN.le 4))
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hN.le _))) he.le) hK0.le)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q4 he.le) hK0.le) _
  · refine (cl m m' (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega))).trans ?_
    have hC0 : 0 ≤ logs C g := logs_nonneg hg0.1 hg0.2.le
    obtain ⟨j, hj⟩ : ∃ j, (m + m') / 2 = j + 1 := ⟨(m + m') / 2 - 1, by omega⟩
    obtain ⟨i, hi⟩ : ∃ i, m + m' + 2 = 5 + i + j := ⟨m + m' + 2 - 5 - j, by omega⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [hj, hi]
    calc e ^ (5 + i + j) * K ^ (j + 1) = e ^ 5 * K * (e ^ i * (e * K) ^ j) := by
          rw [mul_pow]; ring
      _ ≤ e ^ 5 * K * (1 * 1) := by
          have := pow_le_one₀ (n := i) he.le E.e_le
          have := pow_le_one₀ (n := j) (by positivity) E.eK_le
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul ‹e ^ i ≤ 1› this (pow_nonneg (mul_nonneg he.le hK0.le) _) zero_le_one)
            (mul_nonneg (pow_nonneg he.le 5) hK0.le)
      _ = _ := by ring

end PlanarDrift.FlowCoup
