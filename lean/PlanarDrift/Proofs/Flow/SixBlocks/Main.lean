module

public import PlanarDrift.Statements.Flow.Six
public import PlanarDrift.Proofs.Flow.SixBlocks.Vanish
public import PlanarDrift.Proofs.Flow.SixBlocks.Divisions
public import PlanarDrift.Proofs.Closing.Flow1

/-! `Flow.FiveBlocks.Stmt` and `Flow.SixBlocks.Stmt`, §7.6. Without an isolated point either there
are few clusters, or the clusters are the blocks of a division `c₀`; then the expectation of the
chain is `𝔼'` for `c₀`, and `𝔼'` vanishes for all other divisions. The positions with one cluster
(five corrections) or with at most two (six) contribute the error. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace FlowDiff

open FlowClusters

section

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ} {ℓ : ℕ} {A : ℝ}
  {D : Drift → Oper ℓ} {G K : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}

/-- The expectation of a chain is the sum of `𝔼'` over the divisions, if there is an isolated point
or if there are many clusters. -/
theorem meanChain_eq_sum (hμ : IsDriftLaw μ Q) (hℓ : 1 ≤ ℓ) (hD : IsCorrection ℓ A D)
    (hc : Cor μ ℓ A D) {m n e : ℕ} (S : Finset (Fin (m + 1) → Fin (n + 1)))
    (sep : ∀ c ∈ S, ∀ c₀ ∈ S, c ≠ c₀ → ∃ i, ∀ j ≠ i, c j = c i → c₀ i ≠ c₀ j)
    (clus : ∀ z : Fin (m + 1) → Fin 2 → ℤ, NoIsolated ℓ z → ¬FewClusters ℓ e z →
      ∃ c ∈ S, ∀ i j, c i ≠ c j → (ℓ : ℝ) < ‖z i - z j‖) (p : Fin m → Fin 2 → ℤ)
    (hp : ¬FewClusters ℓ e (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)) :
    meanChain μ D Rm p = ∑ c ∈ S, meanBlocks μ D Rm c p := by
  by_cases hz : NoIsolated ℓ (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)
  · obtain ⟨c₀, h0, hfar⟩ := clus _ hz hp
    rw [Finset.sum_eq_single_of_mem c₀ h0 fun c hcS hne => ?_]
    · exact meanChain_eq_blocks hμ hℓ hD c₀ p hfar
    · obtain ⟨i, hi⟩ := sep c hcS c₀ h0 hne
      exact meanBlocks_eq_zero hμ hℓ hD c p fun j hj hij => hfar i j (hi j hj hij)
  · rw [meanChain_eq_zero hc hz]
    obtain ⟨i, hi⟩ := exists_isolated hz
    exact (Finset.sum_eq_zero fun c _ =>
      meanBlocks_eq_zero hμ hℓ hD c p fun j hj _ => hi j hj).symm

end

/-- The term with `m + 1` corrections is the sum over the divisions, up to the sum over the
positions with at most `e + 1` clusters. -/
theorem exists_blocks_bound (m n e : ℕ) (hm : 1 ≤ m) (P : (Fin (m + 1) → Fin (n + 1)) → Prop)
    (sep : ∀ c c₀, P c → P c₀ → c ≠ c₀ → ∃ i, ∀ j ≠ i, c j = c i → c₀ i ≠ c₀ j)
    (clus : ∀ (ℓ : ℕ) (z : Fin (m + 1) → Fin 2 → ℤ), NoIsolated ℓ z → ¬FewClusters ℓ e z →
      ∃ c, P c ∧ ∀ i j, c i ≠ c j → (ℓ : ℝ) < ‖z i - z j‖) :
    ∃ N C : ℕ, ∀ {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ} {ℓ : ℕ} {A : ℝ}
      {D : Drift → Oper ℓ} {G K : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ},
      IsDriftLaw μ Q → IsCorrection ℓ A D → Cor μ ℓ A D → Level G K ℓ Rm (∫ d, D d ∂μ) →
      |diffusivityTerm μ K Rm D m - ∑ᶠ (c : Fin (m + 1) → Fin (n + 1)) (_ : P c),
          diffusivityBlocks μ K Rm D c| ≤ N * (9 * G ^ 2 * ((2 * A) ^ (m + 1) * G ^ m)) *
        (C * (ℓ : ℝ) ^ C * K ^ (if e = 0 then 0 else e + 1)) := by
  classical
  obtain ⟨C, hC⟩ := exists_sum_few m e hm
  set S : Finset (Fin (m + 1) → Fin (n + 1)) := Finset.univ.filter P with hS
  have mem {c} : c ∈ S ↔ P c := by simp [hS]
  refine ⟨1 + S.card, C, fun {μ _ Q ℓ A D G K Rm} hμ hD hc h => ?_⟩
  have hG := h.one_le
  have hA := hc.two_nonneg
  have hK := h.length
  have hℓ : 1 ≤ ℓ := by have := h.three_le; omega
  set T := ∫ d, D d ∂μ with hT
  set W := 9 * G ^ 2 * ((2 * A) ^ (m + 1) * G ^ m) with hW
  have hW0 : 0 ≤ W := by positivity
  set B : Set (Fin m → Fin 2 → ℤ) :=
    {p | FewClusters ℓ e (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)} with hB
  have e1 (p) : B.indicator (fun p => ENNReal.ofReal (chainWeight K ℓ p)) p =
      ENNReal.ofReal (B.indicator (chainWeight K ℓ) p) := by
    by_cases hp : p ∈ B <;> simp [hp]
  obtain ⟨s1, s2⟩ := summable_of_ofReal (f := B.indicator (chainWeight K ℓ))
    (fun p => indicator_nonneg (fun p _ => chainWeight_nonneg K ℓ p) p) (by positivity)
    ((tsum_congr fun p => (e1 p).symm).trans_le (hC K ℓ hK hℓ))
  set w : (Fin m → Fin 2 → ℤ) → Fin 2 → ℤ := fun p =>
    (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m) with hw
  set F : (Fin m → Fin 2 → ℤ) → ℝ := fun p => secondMoment K Rm T (meanChain μ D Rm p) (w p)
  set f : (Fin (m + 1) → Fin (n + 1)) → (Fin m → Fin 2 → ℤ) → ℝ := fun c p =>
    secondMoment K Rm T (meanBlocks μ D Rm c p) (w p)
  have b1 (p) : |F p| ≤ W * chainWeight K ℓ p := abs_term_le hc h p
  have b2 (c p) : |f c p| ≤ W * chainWeight K ℓ p := abs_blocks_le hc h c p
  have s3 : Summable F :=
    .of_norm_bounded ((summable_chainWeight hK hℓ m).mul_left W) b1
  have s4 (c) : Summable (f c) := summable_blocks hc h c
  have e2 : diffusivityTerm μ K Rm D m - ∑ᶠ (c : Fin (m + 1) → Fin (n + 1)) (_ : P c),
      diffusivityBlocks μ K Rm D c = ∑' p, (F p - ∑ c ∈ S, f c p) := by
    have e3 : ∑ᶠ (c : Fin (m + 1) → Fin (n + 1)) (_ : P c), diffusivityBlocks μ K Rm D c =
        ∑ c ∈ S, ∑' p, f c p := by
      rw [finsum_eq_sum_of_fintype, hS, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => finsum_eq_if.trans ?_
      rw [diffusivityBlocks_eq hc h]
    rw [e3, diffusivityTerm_eq hc h, s3.tsum_sub (summable_sum fun c _ => s4 c),
      Summable.tsum_finsetSum fun c _ => s4 c]
  have b3 (p) : |F p - ∑ c ∈ S, f c p| ≤
      (1 + S.card : ℕ) * W * B.indicator (chainWeight K ℓ) p := by
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp]
      have b4 : |∑ c ∈ S, f c p| ≤ S.card * (W * chainWeight K ℓ p) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_card_nsmul S _ _ fun c _ => b2 c p).trans_eq (nsmul_eq_mul _ _))
      push_cast
      linarith [abs_sub (F p) (∑ c ∈ S, f c p), b1 p]
    · have e4 := meanChain_eq_sum (Rm := Rm) hμ hℓ hD hc S
        (fun c h1 c₀ h2 => sep c c₀ (mem.1 h1) (mem.1 h2))
        (fun z h1 h2 => (clus ℓ z h1 h2).imp fun c h => ⟨mem.2 h.1, h.2⟩) p hp
      obtain ⟨Φ, hΦ⟩ := h.exists_second (w p)
      have e5 : F p = ∑ c ∈ S, f c p := by
        simp only [F, f, ← hΦ, e4, map_sum]
      rw [e5, sub_self, abs_zero, indicator_of_notMem hp, mul_zero]
  rw [e2]
  refine (abs_tsum_le (s1.mul_left _) b3).2.trans ?_
  rw [tsum_mul_left]
  gcongr

/-- The bounds of the statements from the one above: `K ^ k` is `1` or `K ^ 2`. -/
theorem exists_blocks_logs (m n e : ℕ) (hm : 1 ≤ m) (P : (Fin (m + 1) → Fin (n + 1)) → Prop)
    (sep : ∀ c c₀, P c → P c₀ → c ≠ c₀ → ∃ i, ∀ j ≠ i, c j = c i → c₀ i ≠ c₀ j)
    (clus : ∀ (ℓ : ℕ) (z : Fin (m + 1) → Fin 2 → ℤ), NoIsolated ℓ z → ¬FewClusters ℓ e z →
      ∃ c, P c ∧ ∀ i j, c i ≠ c j → (ℓ : ℝ) < ‖z i - z j‖) (L : ℕ) :
    ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ)
      (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
      (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace)
      (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ → IsRange L g σ K ℓ A →
      IsFreeBond σ K ℓ R → IsDriftLaw μ Q → IsCorrection ℓ A D →
      |diffusivityTerm μ K (lawBond μ K R D) D m -
          ∑ᶠ (c : Fin (m + 1) → Fin (n + 1)) (_ : P c),
            diffusivityBlocks μ K (lawBond μ K R D) D c| ≤
        logs C g * (g ^ (49 / 100 : ℝ)) ^ (m + 1) * K ^ (if e = 0 then 0 else e + 1) := by
  obtain ⟨C₁, g₁, hg₁, H1⟩ := exists_levels Flow.MeanBond.proof Flow.MeanDot.proof
    Flow.MeanSum.proof L
  obtain ⟨N, C₂, H2⟩ := exists_blocks_bound m n e hm P sep clus
  have b1 := LogBd.logs C₁
  have b2 := LogBd.logs L
  obtain ⟨C, hC⟩ := ((LogBd.const (Nat.cast_nonneg N)).mul
    (((LogBd.const (by norm_num : (0 : ℝ) ≤ 9)).mul (b1.pow 2)).mul
      ((((LogBd.const zero_le_two).mul b2).pow (m + 1)).mul (b1.pow m)))).mul
        ((LogBd.const (Nat.cast_nonneg C₂)).mul (b2.pow C₂))
  refine ⟨C, g₁, hg₁, fun g σ K A ℓ R D μ _ Q hg hr hR hμ hD => ?_⟩
  have hgm := hr.g_mem
  have hℓ : 1 ≤ ℓ := by have := hr.three_le; omega
  have hK := hr.length_mem.1
  have hc := Cor.of Flow.MeanCorrection.proof Flow.Isolated.proof hμ hℓ hD
  have hT : IsMeanCorrection ℓ A (∫ d, D d ∂μ) :=
    (Flow.MeanCorrection.proof μ Q hμ ℓ A D hℓ hD).1.2
  have hl : Level (logs C₁ g) K ℓ (lawBond μ K R D) (∫ d, D d ∂μ) :=
    (H1 g σ K K A ℓ R R _ hg ⟨hr, hr, le_rfl, by linarith, hR, hR⟩ hT).fst
  refine (H2 hμ hD hc hl).trans ?_
  have hF := (hC g hgm).2
  have p1 : 0 ≤ logs C₁ g := logs_nonneg hgm.1 hgm.2.le
  have p2 : 0 ≤ logs L g := logs_nonneg hgm.1 hgm.2.le
  obtain ⟨hε, -⟩ := eps_mem hgm
  have hA := hc.two_nonneg
  have hA1 := hr.size_le
  have hℓl := hr.side_le
  set ε := g ^ (49 / 100 : ℝ)
  set l := logs L g
  set G := logs C₁ g
  have hA2 : (2 * A) ^ (m + 1) ≤ (2 * l) ^ (m + 1) * ε ^ (m + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hA (by linarith) _
  set k := if e = 0 then 0 else e + 1
  calc _ ≤ N * (9 * G ^ 2 * (((2 * l) ^ (m + 1) * ε ^ (m + 1)) * G ^ m)) *
        (C₂ * l ^ C₂ * K ^ k) := by gcongr
    _ = N * (9 * G ^ 2 * ((2 * l) ^ (m + 1) * G ^ m)) * (C₂ * l ^ C₂) * ε ^ (m + 1) * K ^ k := by
        ring
    _ ≤ _ := by gcongr

end FlowDiff

open FlowDiff FlowClusters

/-- §7.6, five corrections. -/
theorem Flow.FiveBlocks.proof : Flow.FiveBlocks.Stmt := by
  intro L
  have h := exists_blocks_logs 4 1 0 (by norm_num) IsFiveBlocks
    (fun _ _ h h₀ hne => five_separated h h₀ hne) (fun _ _ h1 h2 => five_clusters h1 h2) L
  simpa only [ite_true, pow_zero, mul_one] using h

/-- §7.6, six corrections. -/
theorem Flow.SixBlocks.proof : Flow.SixBlocks.Stmt := by
  intro L
  exact exists_blocks_logs 5 2 1 (by norm_num) IsSixBlocks
    (fun _ _ h h₀ hne => six_separated h h₀ hne) (fun _ _ h1 h2 => six_clusters h1 h2) L

end PlanarDrift
