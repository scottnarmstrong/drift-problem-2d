module

public import PlanarDrift.Proofs.Flow.Diffusivity.Bounds
public import PlanarDrift.Proofs.Flow.Diffusivity.Near
public import PlanarDrift.Proofs.Flow.Clusters.Isolated
public import PlanarDrift.Proofs.Flow.Clusters.Sums

/-! `Flow.SecondOrders.Stmt`, §7.6: the sizes of the terms of the expansion of the modified
diffusivity, from the bounds of `Terms.lean` and `Near.lean`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowDiff

/-- `εK ≤ 1` in the range of the lengths, §7.6. -/
theorem eventually_eps_length : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), ∀ K : ℝ,
    K ≤ 3 * g ^ (-(1 / 3) : ℝ) → g ^ (49 / 100 : ℝ) * K ≤ 1 := by
  filter_upwards [eventually_const_mul_rpow_le 3 (show (0 : ℝ) < 49 / 100 - 1 / 3 by norm_num)
    one_pos, eventually_pos] with g h1 hg K hK
  have hε := Real.rpow_nonneg hg.le (49 / 100 : ℝ)
  calc _ ≤ g ^ (49 / 100 : ℝ) * (3 * g ^ (-(1 / 3) : ℝ)) := by gcongr
    _ = 3 * (g ^ (49 / 100 : ℝ) * g ^ (-(1 / 3) : ℝ)) := by ring
    _ ≤ 1 := by rwa [← Real.rpow_add hg, ← sub_eq_add_neg]

/-- The power of `K` given by the number of clusters is compensated by the powers of `ε`. -/
theorem pow_eps_length_le {ε K : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hK : 0 ≤ K) (h : ε * K ≤ 1)
    {m : ℕ} (hm : 4 ≤ m) : ε ^ (m + 1) * K ^ ((m + 1) / 2) ≤ ε ^ 5 * K ^ 2 := by
  obtain ⟨j, i, h1, h2⟩ : ∃ j i, m + 1 = 5 + j + i ∧ (m + 1) / 2 = 2 + j :=
    ⟨(m + 1) / 2 - 2, m + 1 - 5 - ((m + 1) / 2 - 2), by omega, by omega⟩
  rw [h2, h1]
  calc _ = ε ^ 5 * K ^ 2 * ((ε * K) ^ j * ε ^ i) := by ring
    _ ≤ ε ^ 5 * K ^ 2 * (1 * 1) := by
      gcongr
      · exact pow_le_one₀ (by positivity) h
      · exact pow_le_one₀ hε hε1
    _ = _ := by ring

end PlanarDrift.FlowDiff

namespace PlanarDrift

open FlowDiff in
theorem Flow.SecondOrders.proof_of (h1 : Flow.MeanBond.Stmt) (h2 : Flow.MeanDot.Stmt)
    (h3 : Flow.MeanSum.Stmt) (h4 : Flow.MeanCorrection.Stmt) : Flow.SecondOrders.Stmt := by
  intro L
  obtain ⟨C₁, g₁, hg₁, H1⟩ := exists_levels h1 h2 h3 L
  obtain ⟨g₂, hg₂, H2⟩ := (mem_nhdsGT_iff_exists_Ioc_subset (a := (0 : ℝ))).1
    eventually_eps_length
  obtain ⟨B, hB, N⟩ := exists_term_near
  obtain ⟨Ca, HA⟩ := exists_term_all Flow.ClusterAll.proof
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
  -- the constants
  have b1 := LogBd.logs C₁
  have b2 := LogBd.logs L
  obtain ⟨C₃, hC₃⟩ := ((LogBd.const hB).mul (b1.pow 11)).mul
    (((LogBd.const zero_le_one).add ((LogBd.const zero_le_two).mul b2)).pow 3)
  obtain ⟨C₄, hC₄⟩ := (((LogBd.const (by norm_num : (0 : ℝ) ≤ 9)).mul (b1.pow 2)).mul
    (((LogBd.const zero_le_two).mul b2).mul b1)).mul
      ((LogBd.const (Nat.cast_nonneg Ca)).mul (b2.pow Ca))
  obtain ⟨C₅, hC₅⟩ := LogBd.sum (Finset.range 39) (f := fun m g => 9 * logs C₁ g ^ 2 *
    ((2 * logs L g) ^ (m + 1) * logs C₁ g ^ m) * (Cc m * logs L g ^ Cc m)) fun m =>
      (((LogBd.const (by norm_num : (0 : ℝ) ≤ 9)).mul (b1.pow 2)).mul
        ((((LogBd.const zero_le_two).mul b2).pow (m + 1)).mul (b1.pow m))).mul
          ((LogBd.const (Nat.cast_nonneg (Cc m))).mul (b2.pow (Cc m)))
  refine ⟨C₃ + C₄ + C₅, min g₁ g₂, lt_min hg₁ hg₂,
    fun g σ K K' A ℓ R R' D μ _ Q hg h hμ hD => ?_⟩
  have hgm := h.range.g_mem
  have hℓ : 1 ≤ ℓ := by have := h.range.three_le; omega
  have hc := Cor.of h4 (Flow.Isolated.proof_of h4) hμ hℓ hD
  have hl := H1 g σ K K' A ℓ R R' _ (hg.trans (min_le_left _ _)) h (h4 μ Q hμ ℓ A D hℓ hD).1.2
  obtain ⟨hε, hε1⟩ := eps_mem hgm
  have hεK := H2 ⟨hgm.1, hg.trans (min_le_right _ _)⟩ K h.range.length_mem.2
  have hC3 := (hC₃ g hgm).2.trans (logs_mono (by omega : C₃ ≤ C₃ + C₄ + C₅) hgm)
  have hC4 := (hC₄ g hgm).2.trans (logs_mono (by omega : C₄ ≤ C₃ + C₄ + C₅) hgm)
  have hC5 := (hC₅ g hgm).2.trans (logs_mono (by omega : C₅ ≤ C₃ + C₄ + C₅) hgm)
  have hAl := h.range.size_le
  have hℓl := h.range.side_le
  have p2 : 0 ≤ logs L g := logs_nonneg hgm.1 hgm.2.le
  have hK := h.range.length_mem.1
  have hG := hl.fst.one_le
  have hA := hc.two_nonneg
  set ε := g ^ (49 / 100 : ℝ)
  set l := logs L g
  set G := logs C₁ g
  set Λ := logs (C₃ + C₄ + C₅) g
  have hA2 : 2 * A ≤ 2 * l * ε := by linarith
  have hG0 : 0 ≤ G := by linarith
  refine ⟨fun m hm => ?_, fun m => ⟨?_, fun hm hm' => ?_⟩⟩
  · obtain ⟨n1, n2⟩ := N hc hε1 hl m (by omega)
    have e1 : (2 * A) ^ (m + 1) ≤ (1 + 2 * l) ^ 3 * ε ^ 2 := by
      calc _ ≤ (2 * l * ε) ^ (m + 1) := by gcongr
        _ = (2 * l) ^ (m + 1) * ε ^ (m + 1) := mul_pow _ _ _
        _ ≤ (1 + 2 * l) ^ (m + 1) * ε ^ 2 := by
          gcongr ?_ ^ _ * ?_
          · linarith
          · exact pow_le_pow_of_le_one hε.le hε1 (by omega)
        _ ≤ _ := by
          gcongr
          · linarith
          · omega
    have e2 : G ^ m ≤ G ^ 2 := pow_le_pow_right₀ hG (by omega)
    constructor
    · refine n1.trans ?_
      calc _ ≤ B * G ^ 7 * ((1 + 2 * l) ^ 3 * ε ^ 2 * G ^ 2) := by gcongr
        _ = B * G ^ 9 * (1 + 2 * l) ^ 3 * ε ^ 2 := by ring
        _ ≤ B * G ^ 11 * (1 + 2 * l) ^ 3 * ε ^ 2 := by
          gcongr
          · norm_num
        _ ≤ _ := by gcongr
    · refine n2.trans ?_
      calc _ ≤ B * G ^ 9 * ((1 + 2 * l) ^ 3 * ε ^ 2 * G ^ 2) * (K ^ 2)⁻¹ := by gcongr
        _ = B * G ^ 11 * (1 + 2 * l) ^ 3 * ε ^ 2 * (K ^ 2)⁻¹ := by ring
        _ ≤ _ := by gcongr
  · refine (HA hc hl.fst m).2.trans ?_
    have e1 : 9 * G ^ 2 ≤ (9 * G ^ 2) ^ (m + 1) :=
      le_self_pow₀ (by nlinarith [one_le_pow₀ (n := 2) hG]) (by omega)
    calc _ ≤ (9 * G ^ 2) ^ (m + 1) * ((2 * l * ε) ^ (m + 1) * G ^ (m + 1)) *
          (Ca * l ^ Ca * K) ^ (m + 1) := by
          gcongr
          · omega
      _ = (9 * G ^ 2 * (2 * l * G) * (Ca * l ^ Ca) * ε * K) ^ (m + 1) := by
          simp only [← mul_pow]
          congr 1
          ring
      _ ≤ _ := by gcongr
  · refine (HC m (by omega) hc hl.fst).trans ?_
    have e1 := pow_eps_length_le hε.le hε1 (by linarith) hεK hm
    have e2 : 9 * G ^ 2 * ((2 * l) ^ (m + 1) * G ^ m) * (Cc m * l ^ Cc m) ≤ Λ := by
      refine le_trans ?_ hC5
      exact Finset.single_le_sum (f := fun m => 9 * G ^ 2 * ((2 * l) ^ (m + 1) * G ^ m) *
        (Cc m * l ^ Cc m)) (fun i _ => by positivity) (Finset.mem_range.2 hm')
    have p3 : 0 ≤ Λ := le_trans (by positivity) e2
    calc _ ≤ 9 * G ^ 2 * ((2 * l * ε) ^ (m + 1) * G ^ m) *
          (Cc m * l ^ Cc m * K ^ ((m + 1) / 2)) := by gcongr
      _ = 9 * G ^ 2 * ((2 * l) ^ (m + 1) * G ^ m) * (Cc m * l ^ Cc m) *
          (ε ^ (m + 1) * K ^ ((m + 1) / 2)) := by rw [mul_pow (2 * l)]; ring
      _ ≤ Λ * (ε ^ 5 * K ^ 2) := by gcongr
      _ = _ := by ring

end PlanarDrift
