module

public import PlanarDrift.Statements.Flow.Six
public import PlanarDrift.Proofs.Closing.Flow1

/-! `Flow.HighOrders.Stmt`, §7.6: the terms with at least five and less than 40
corrections are at most `Λ ε⁵ K`.

Five and six corrections are divided into blocks (`Flow.FiveBlocks.Stmt`, `Flow.SixBlocks.Stmt`),
and the divisions are bounded by `Flow.BlocksMixed.Stmt` and `Flow.BlocksShort.Stmt`. For seven
and more corrections the bound of the clusters (`Flow.ClusterSum.Stmt`) is sufficient. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowHigh

/-- A sum over some of the elements of a finite type, bounded by the number of all of them. -/
theorem abs_finsum_cond_le {ι : Type*} [Fintype ι] {p : ι → Prop} {f : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, p i → |f i| ≤ B) : |∑ᶠ (i) (_ : p i), f i| ≤ Fintype.card ι * B := by
  classical
  rw [finsum_eq_sum_of_fintype]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B fun i _ => ?_).trans
    (le_of_eq (by rw [nsmul_eq_mul, Finset.card_univ]))
  rw [finsum_eq_if]
  split_ifs with hi
  · exact h i hi
  · rwa [abs_zero]

/-- With at least seven corrections the clusters give the bound `ε⁵ K`. -/
theorem pow_eps_length_le_one {ε K : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hK : 0 ≤ K) (h : ε * K ≤ 1)
    {m : ℕ} (hm : 6 ≤ m) : ε ^ (m + 1) * K ^ ((m + 1) / 2) ≤ ε ^ 5 * K := by
  obtain ⟨j, i, h1, h2⟩ : ∃ j i, m + 1 = 5 + j + i ∧ (m + 1) / 2 = 1 + j :=
    ⟨(m + 1) / 2 - 1, m + 1 - 5 - ((m + 1) / 2 - 1), by omega, by omega⟩
  rw [h2, h1]
  calc _ = ε ^ 5 * K * ((ε * K) ^ j * ε ^ i) := by ring
    _ ≤ ε ^ 5 * K := mul_le_of_le_one_right (mul_nonneg (pow_nonneg hε 5) hK)
      ((mul_le_mul (pow_le_one₀ (mul_nonneg hε hK) h) (pow_le_one₀ hε hε1) (pow_nonneg hε i)
        zero_le_one).trans_eq (one_mul 1))

/-- The bound of the clusters, with `A ≤ l ε` and `ℓ ≤ l`: a bound `Λ` of the factor without
`ε` and `K` gives `Λ ε⁵ K`. -/
private theorem cluster_term_le {G A l ε ℓ K C Λ : ℝ} {m j k : ℕ} (hA : 0 ≤ 2 * A)
    (hAl : 2 * A ≤ 2 * l * ε) (hG : 0 ≤ G) (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ) (hℓl : ℓ ≤ l) (hK : 0 ≤ K)
    (e1 : ε ^ (m + 1) * K ^ k ≤ ε ^ 5 * K)
    (e2 : 9 * G ^ 2 * ((2 * l) ^ (m + 1) * G ^ m) * (C * l ^ j) ≤ Λ)
    (hΛ : 0 ≤ Λ) (hε : 0 ≤ ε) :
    9 * G ^ 2 * ((2 * A) ^ (m + 1) * G ^ m) * (C * ℓ ^ j * K ^ k) ≤ Λ * (ε ^ 5 * K) := by
  have h9 : (0 : ℝ) ≤ 9 * G ^ 2 := mul_nonneg (by norm_num) (sq_nonneg G)
  have hGm : (0 : ℝ) ≤ G ^ m := pow_nonneg hG m
  have hAε : (0 : ℝ) ≤ (2 * l * ε) ^ (m + 1) := pow_nonneg (hA.trans hAl) _
  have hl : (0 : ℝ) ≤ C * l ^ j := mul_nonneg hC (pow_nonneg (hℓ.trans hℓl) j)
  have h1 : 9 * G ^ 2 * ((2 * A) ^ (m + 1) * G ^ m) ≤
      9 * G ^ 2 * ((2 * l * ε) ^ (m + 1) * G ^ m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA hAl _) hGm) h9
  have h2 : C * ℓ ^ j * K ^ k ≤ C * l ^ j * K ^ k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ hℓl j) hC)
      (pow_nonneg hK k)
  refine (mul_le_mul h1 h2 (mul_nonneg (mul_nonneg hC (pow_nonneg hℓ j)) (pow_nonneg hK k))
    (mul_nonneg h9 (mul_nonneg hAε hGm))).trans ?_
  calc _ = 9 * G ^ 2 * ((2 * l) ^ (m + 1) * G ^ m) * (C * l ^ j) * (ε ^ (m + 1) * K ^ k) := by
        rw [mul_pow (2 * l)]; ring
    _ ≤ Λ * (ε ^ 5 * K) := mul_le_mul e2 e1 (mul_nonneg (pow_nonneg hε _) (pow_nonneg hK k)) hΛ

end PlanarDrift.FlowHigh

namespace PlanarDrift

open FlowDiff FlowHigh in
theorem Flow.HighOrders.proof_of (h1 : Flow.FiveBlocks.Stmt) (h2 : Flow.SixBlocks.Stmt)
    (h3 : Flow.BlocksMixed.Stmt) (h4 : Flow.BlocksShort.Stmt) : Flow.HighOrders.Stmt := by
  intro L
  obtain ⟨C₁, g₁, hg₁, H1⟩ := h1 L
  obtain ⟨C₂, g₂, hg₂, H2⟩ := h2 L
  obtain ⟨C₃, g₃, hg₃, H3⟩ := h3 L
  obtain ⟨C₄, g₄, hg₄, H4⟩ := h4 L
  obtain ⟨C₅, g₅, hg₅, H5⟩ :=
    exists_levels Flow.MeanBond.proof Flow.MeanDot.proof Flow.MeanSum.proof L
  obtain ⟨g₆, hg₆, H6⟩ := (mem_nhdsGT_iff_exists_Ioc_subset (a := (0 : ℝ))).1
    eventually_eps_length
  have hcl : ∀ m : ℕ, ∃ C : ℕ, 3 ≤ m → ∀ {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ}
      {A : ℝ} {D : Drift → Oper ℓ} {G K : ℝ}
      {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}, Cor μ ℓ A D →
      Level G K ℓ Rm (∫ d, D d ∂μ) →
        |diffusivityTerm μ K Rm D m| ≤ 9 * G ^ 2 * ((2 * A) ^ (m + 1) * G ^ m) *
          (C * (ℓ : ℝ) ^ C * K ^ ((m + 1) / 2)) := fun m => by
    by_cases hm : 3 ≤ m
    · obtain ⟨C, hC⟩ := exists_term_cluster Flow.ClusterSum.proof m hm
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose Cc HC using hcl
  have b1 := LogBd.logs C₅
  have b2 := LogBd.logs L
  have b34 := (LogBd.const (by norm_num : (0 : ℝ) ≤ 729)).mul
    ((LogBd.logs C₃).add (LogBd.logs C₄))
  obtain ⟨C₆, hC₆⟩ := ((LogBd.logs C₁).add (LogBd.logs C₂)).add b34
  obtain ⟨C₇, hC₇⟩ := LogBd.sum (Finset.range 39) (f := fun m g => 9 * logs C₅ g ^ 2 *
    ((2 * logs L g) ^ (m + 1) * logs C₅ g ^ m) * (Cc m * logs L g ^ Cc m)) fun m =>
      (((LogBd.const (by norm_num : (0 : ℝ) ≤ 9)).mul (b1.pow 2)).mul
        ((((LogBd.const zero_le_two).mul b2).pow (m + 1)).mul (b1.pow m))).mul
          ((LogBd.const (Nat.cast_nonneg (Cc m))).mul (b2.pow (Cc m)))
  refine ⟨C₆ + C₇, min (min (min g₁ g₂) (min g₃ g₄)) (min g₅ g₆), by
    have : (0 : ℝ) < g₆ := hg₆
    positivity, fun g σ K A ℓ R D μ _ Q hg h hf hμ hD m hm hm' => ?_⟩
  simp only [le_min_iff] at hg
  obtain ⟨⟨⟨hg1, hg2⟩, hg3, hg4⟩, hg5, hg6⟩ := hg
  have hgm := h.g_mem
  obtain ⟨hε, hε1⟩ := eps_mem hgm
  have hK := h.length_mem.1
  have hεK := H6 ⟨hgm.1, hg6⟩ K h.length_mem.2
  have hC6 := (hC₆ g hgm).2.trans (logs_mono (Nat.le_add_right C₆ C₇) hgm)
  have hC7 := (hC₇ g hgm).2.trans (logs_mono (Nat.le_add_left C₇ C₆) hgm)
  set Λ := logs (C₆ + C₇) g with hΛ
  have hΛ0 : 0 ≤ Λ := logs_nonneg hgm.1 hgm.2.le
  have n1 : 0 ≤ logs C₁ g := logs_nonneg hgm.1 hgm.2.le
  have n2 : 0 ≤ logs C₂ g := logs_nonneg hgm.1 hgm.2.le
  have n3 : 0 ≤ logs C₃ g := logs_nonneg hgm.1 hgm.2.le
  have n4 : 0 ≤ logs C₄ g := logs_nonneg hgm.1 hgm.2.le
  by_cases h45 : m = 4
  · subst h45
    set ε := g ^ (49 / 100 : ℝ) with hεd
    have a1 := H1 g σ K A ℓ R D μ Q hg1 h hf hμ hD
    have m3 := (H3 g σ K A ℓ R D μ Q hg3 h hf hμ hD).1
    have m4 := (H4 g σ K A ℓ R D μ Q hg4 h hf hμ hD).1
    have hε5 : 0 ≤ ε ^ 5 := pow_nonneg hε.le 5
    have a2 := abs_finsum_cond_le (ι := Fin 5 → Fin 2) (p := IsFiveBlocks)
      (f := fun c => diffusivityBlocks μ K (lawBond μ K R D) D c)
      (B := (logs C₃ g + logs C₄ g) * ε ^ 5) (mul_nonneg (add_nonneg n3 n4) hε5) fun c hc => by
        by_cases hco : IsConsecutive c
        · exact (m4 c hc hco).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left n3) hε5)
        · exact (m3 c hc hco).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right n4) hε5)
    have e : (Fintype.card (Fin 5 → Fin 2) : ℝ) = 32 := by norm_num
    rw [e] at a2
    have a3 := abs_sub_abs_le_abs_sub (diffusivityTerm μ K (lawBond μ K R D) D 4)
      (∑ᶠ (c : Fin 5 → Fin 2) (_ : IsFiveBlocks c), diffusivityBlocks μ K (lawBond μ K R D) D c)
    have a4 : logs C₁ g + 32 * (logs C₃ g + logs C₄ g) ≤ Λ := by
      linarith only [hC6, n2, n3, n4]
    calc _ ≤ (logs C₁ g + 32 * (logs C₃ g + logs C₄ g)) * ε ^ 5 := by linarith only [a1, a2, a3]
      _ ≤ Λ * ε ^ 5 := mul_le_mul_of_nonneg_right a4 hε5
      _ ≤ Λ * ε ^ 5 * K := le_mul_of_one_le_right (mul_nonneg hΛ0 hε5) hK
  by_cases h56 : m = 5
  · subst h56
    set ε := g ^ (49 / 100 : ℝ) with hεd
    have a1 := H2 g σ K A ℓ R D μ Q hg2 h hf hμ hD
    have m3 := (H3 g σ K A ℓ R D μ Q hg3 h hf hμ hD).2
    have m4 := (H4 g σ K A ℓ R D μ Q hg4 h hf hμ hD).2
    have hε6 : 0 ≤ ε ^ 6 := pow_nonneg hε.le 6
    have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
    have a2 := abs_finsum_cond_le (ι := Fin 6 → Fin 3) (p := IsSixBlocks)
      (f := fun c => diffusivityBlocks μ K (lawBond μ K R D) D c)
      (B := (logs C₃ g + logs C₄ g) * ε ^ 6 * K ^ 2)
      (mul_nonneg (mul_nonneg (add_nonneg n3 n4) hε6) hK2) fun c hc => by
        by_cases hco : IsConsecutive c
        · refine (m4 c hc hco).trans ((le_mul_of_one_le_right (mul_nonneg n4 hε6)
            (one_le_pow₀ hK (n := 2))).trans ?_)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left n3) hε6) hK2
        · exact (m3 c hc hco).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right n4) hε6) hK2)
    have e : (Fintype.card (Fin 6 → Fin 3) : ℝ) = 729 := by norm_num
    rw [e] at a2
    have a3 := abs_sub_abs_le_abs_sub (diffusivityTerm μ K (lawBond μ K R D) D 5)
      (∑ᶠ (c : Fin 6 → Fin 3) (_ : IsSixBlocks c), diffusivityBlocks μ K (lawBond μ K R D) D c)
    have a4 : logs C₂ g + 729 * (logs C₃ g + logs C₄ g) ≤ Λ := by
      linarith only [hC6, n1, n3, n4]
    have a5 : ε ^ 6 * K ^ 2 ≤ ε ^ 5 * K := by
      calc _ = ε ^ 5 * K * (ε * K) := by ring
        _ ≤ ε ^ 5 * K := mul_le_of_le_one_right
          (mul_nonneg (pow_nonneg hε.le 5) (by linarith only [hK])) hεK
    calc _ ≤ (logs C₂ g + 729 * (logs C₃ g + logs C₄ g)) * (ε ^ 6 * K ^ 2) := by
          linarith only [a1, a2, a3]
      _ ≤ Λ * (ε ^ 5 * K) := mul_le_mul a4 a5 (mul_nonneg hε6 hK2) hΛ0
      _ = _ := (mul_assoc _ _ _).symm
  -- seven and more corrections
  have hℓ : 1 ≤ ℓ := by have := h.three_le; omega
  have hc := Cor.of Flow.MeanCorrection.proof Flow.Isolated.proof hμ hℓ hD
  have hl := H5 g σ K K A ℓ R R _ hg5 ⟨h, h, le_rfl, by linarith, hf, hf⟩
    (Flow.MeanCorrection.proof μ Q hμ ℓ A D hℓ hD).1.2
  have hAl := h.size_le
  have hℓl := h.side_le
  have p2 : 0 ≤ logs L g := logs_nonneg hgm.1 hgm.2.le
  have hG := hl.fst.one_le
  have hA := hc.two_nonneg
  set ε := g ^ (49 / 100 : ℝ)
  set l := logs L g
  set G := logs C₅ g
  have hA2 : 2 * A ≤ 2 * l * ε := by linarith only [hAl]
  have hG0 : 0 ≤ G := by linarith only [hG]
  refine (HC m (by omega) hc hl.fst).trans ?_
  have hK0 : 0 ≤ K := by linarith only [hK]
  have e1 := pow_eps_length_le_one hε.le hε1 hK0 hεK (by omega : 6 ≤ m)
  have e2 : 9 * G ^ 2 * ((2 * l) ^ (m + 1) * G ^ m) * (Cc m * l ^ Cc m) ≤ Λ := by
    refine le_trans ?_ hC7
    refine Finset.single_le_sum (f := fun m => 9 * G ^ 2 * ((2 * l) ^ (m + 1) * G ^ m) *
      (Cc m * l ^ Cc m)) (fun i _ => ?_) (Finset.mem_range.2 hm')
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg G))
      (mul_nonneg (pow_nonneg (mul_nonneg zero_le_two p2) _) (pow_nonneg hG0 _)))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p2 _))
  exact (cluster_term_le hA hA2 hG0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hℓl hK0 e1 e2 hΛ0
    hε.le).trans_eq (mul_assoc _ _ _).symm

end PlanarDrift
