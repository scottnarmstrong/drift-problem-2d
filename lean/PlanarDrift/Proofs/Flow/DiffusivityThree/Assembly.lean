module

public import PlanarDrift.Statements.Flow.FourStep
public import PlanarDrift.Statements.Flow.Six
public import PlanarDrift.Statements.Flow.ThreeShort
public import PlanarDrift.Proofs.Flow.DiffusivityThree.Core
public import PlanarDrift.Proofs.Flow.Diffusivity.FourSecond
public import PlanarDrift.Proofs.Closing.Flow1

/-! `Flow.DiffusivityThree.Stmt` (Proposition 7.11, (7.23), §7.6, and the
assembly of §7.6) from its parts: the expansion `Flow.Moment.Stmt` at the six lengths
`K/j`, `K'/j`, `j = 1, 2, 4`, the contribution of the mean `Flow.MeanMoment.Stmt`, the terms with
two to four corrections, `Flow.HighOrders.Stmt`, and `Flow.SecondOrders.Stmt` for the tail. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowDiffThree

/-- The end of the proof: `4 three ã` is the sum of the series and of the mean. -/
theorem abs_three_final (f M : ℝ → ℝ) (K K' : ℝ) {σ z lam ε Cs Lm C : ℝ}
    (hC : Cs + 1024 * Lm ≤ C) (hLm : 0 ≤ Lm) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hser : |three (fun k => 4 * (f k - σ) - M k) K' - three (fun k => 4 * (f k - σ) - M k) K +
        9 / 16 * (z ^ 2 / (2 * Real.pi ^ 2 * σ ^ 3) * lam)| ≤
      Cs * (ε ^ 2 * (K ^ 4)⁻¹ + ε ^ 3 * (K ^ 2)⁻¹ + ε ^ 4 * K⁻¹ + ε ^ 5 * K))
    (hM : |three M K' - three M K| ≤ 1024 * Lm * (ε ^ 2 * (K ^ 4)⁻¹)) :
    |three f K' - three f K + 9 / 16 * (z ^ 2 / (8 * Real.pi ^ 2 * σ ^ 3)) * lam| ≤
      C * (ε ^ 2 * (K ^ 4)⁻¹ + ε ^ 3 * (K ^ 2)⁻¹ + ε ^ 4 * K⁻¹ + ε ^ 5 * K) := by
  have X1n : 0 ≤ ε ^ 2 * (K ^ 4)⁻¹ := mul_nonneg (pow_nonneg hε 2) (by positivity)
  have X2n : 0 ≤ ε ^ 3 * (K ^ 2)⁻¹ := mul_nonneg (pow_nonneg hε 3) (by positivity)
  have X3n : 0 ≤ ε ^ 4 * K⁻¹ := mul_nonneg (pow_nonneg hε 4) (by positivity)
  have X4n : 0 ≤ ε ^ 5 * K := mul_nonneg (pow_nonneg hε 5) hK
  set E := ε ^ 2 * (K ^ 4)⁻¹ + ε ^ 3 * (K ^ 2)⁻¹ + ε ^ 4 * K⁻¹ + ε ^ 5 * K with hE
  have En : 0 ≤ E := by linarith only [hE, X1n, X2n, X3n, X4n]
  have e : three f K' - three f K + 9 / 16 * (z ^ 2 / (8 * Real.pi ^ 2 * σ ^ 3)) * lam =
      ((three (fun k => 4 * (f k - σ) - M k) K' - three (fun k => 4 * (f k - σ) - M k) K +
        9 / 16 * (z ^ 2 / (2 * Real.pi ^ 2 * σ ^ 3) * lam)) + (three M K' - three M K)) / 4 := by
    have ec : z ^ 2 / (8 * Real.pi ^ 2 * σ ^ 3) = z ^ 2 / (2 * Real.pi ^ 2 * σ ^ 3) / 4 := by
      rw [div_div]
      congr 1
      ring
    rw [ec]
    simp only [three, smul_eq_mul]
    ring
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num), div_le_iff₀ (by norm_num)]
  refine (abs_add_le _ _).trans ((add_le_add hser hM).trans ?_)
  have w1 : Lm * (ε ^ 2 * (K ^ 4)⁻¹) ≤ Lm * E :=
    mul_le_mul_of_nonneg_left (by linarith only [hE, X2n, X3n, X4n]) hLm
  have w2 := mul_le_mul_of_nonneg_right hC En
  have w3 : 0 ≤ Cs * E := (abs_nonneg _).trans hser
  have w4 := mul_nonneg hLm En
  linarith only [w1, w2, w3, w4]

end PlanarDrift.FlowDiffThree

namespace PlanarDrift

open FlowDiff FlowDiffThree in
theorem Flow.DiffusivityThree.proof_of (hMM : Flow.MeanMoment.Stmt) (hP : Flow.PairThree.Stmt)
    (hT : Flow.TripleStep.Stmt) (hFS : Flow.FourSplit.Stmt) (hFB : Flow.FourBlocks.Stmt)
    (hFR : Flow.FourReturn.Stmt) (hFA : Flow.FourAlternating.Stmt)
    (hH : Flow.HighOrders.Stmt) : Flow.DiffusivityThree.Stmt := by
  intro L
  obtain ⟨g₁, hg₁, H1⟩ := Flow.Moment.proof L
  obtain ⟨C₂, g₂, hg₂, H2⟩ := Flow.SecondOrders.proof L
  obtain ⟨C₃, g₃, hg₃, H3⟩ := Flow.FourSecond.proof L
  obtain ⟨Cm, gm, hgm₀, Hm⟩ := hMM L
  obtain ⟨Cp, gp, hgp, Hp⟩ := hP L
  obtain ⟨Ct, gt, hgt, Ht⟩ := hT L
  obtain ⟨Cs, gs, hgs, Hs⟩ := hFS L
  obtain ⟨Cb, gb, hgb, Hb⟩ := hFB L
  obtain ⟨Cr, gr, hgr, Hr⟩ := hFR L
  obtain ⟨Ca, ga, hga, Ha⟩ := hFA L
  obtain ⟨Ch, gh, hgh, Hh⟩ := hH L
  obtain ⟨g₅, hg₅, H5⟩ := (mem_nhdsGT_iff_exists_Ioc_subset (a := (0 : ℝ))).1
    (eventually_tail_five C₂)
  have lin (x : ℝ) (hx : 0 ≤ x) {f : ℝ → ℝ} (hf : LogBd f) : LogBd fun g => x * f g :=
    (LogBd.const hx).mul hf
  have B1 := lin 2 zero_le_two ((LogBd.logs Cp).add (lin 160 (by norm_num) (.logs Ct)))
  have B2 := lin 8 (by norm_num) ((((LogBd.logs Cs).add (.logs Cb)).add
    ((LogBd.logs Cr).add (.logs Ca))).add (lin 9 (by norm_num) (.logs C₃)))
  have B3 := lin 280 (by norm_num) (.logs Ch)
  have B4 := lin 1024 (by norm_num) (.logs Cm)
  obtain ⟨C, hC⟩ := (((B1.add B2).add B3).add (LogBd.const (by norm_num : (0 : ℝ) ≤ 8))).add B4
  have hg₅' : (0 : ℝ) < g₅ := hg₅
  refine ⟨C, min (min (min g₁ g₂) (min g₃ gm)) (min (min (min gp gt) (min gs gb))
    (min (min gr ga) (min gh g₅))), by positivity,
    fun g σ K K' A ℓ R D μ _ Q hg h hμ hD => ?_⟩
  simp only [le_min_iff] at hg
  obtain ⟨⟨⟨hg1, hg2⟩, hg3, hgm'⟩, ⟨⟨hgp', hgt'⟩, hgs', hgb'⟩, ⟨hgr', hga'⟩, hgh', hg5⟩ := hg
  have hgm := h.range.g_mem
  have hℓ : 1 ≤ ℓ := by have := h.range.three_le; omega
  have hK4 := h.four_le
  have hKK := h.le
  have hK2 := h.le_two
  have hσ : 0 < σ := lt_of_lt_of_le (by norm_num) h.range.sigma_mem.1
  have hε : 0 ≤ g ^ (49 / 100 : ℝ) := Real.rpow_nonneg hgm.1.le _
  have ln {n : ℕ} : 0 ≤ logs n g := logs_nonneg hgm.1 hgm.2.le
  -- all lengths between `1` and `K'`
  have hr : ∀ k : ℝ, 1 ≤ k → k ≤ K' → IsRange L g σ k ℓ A := fun k hk hk' =>
    { h.range with length_mem := ⟨hk, hk'.trans h.range'.length_mem.2⟩ }
  have htwo : ∀ k k' : ℝ, 1 ≤ k → k ≤ k' → k' ≤ 2 * k → k' ≤ K' →
      IsTwoLengths L g σ k k' ℓ A (R k) (R k') := fun k k' hk hkk hk2 hk' =>
    ⟨hr k hk (hkk.trans hk'), hr k' (hk.trans hkk) hk', hkk, hk2, h.free k hk,
      h.free k' (hk.trans hkk)⟩
  have hTm : IsMeanCorrection ℓ A (∫ b, D b ∂μ) :=
    (Flow.MeanCorrection.proof μ Q hμ ℓ A D hℓ hD).1.2
  obtain ⟨c₀, c₁, Hc⟩ := Hm g σ A ℓ _ hgm' hTm
  obtain ⟨-, T1, T2⟩ := H5 ⟨hgm.1, hg5⟩ K' (by linarith) h.range'.length_mem.2
  -- the series
  have hser := abs_three_series_le (ε := g ^ (49 / 100 : ℝ))
    (c := leadingStrength μ D ^ 2 / (2 * Real.pi ^ 2 * σ ^ 3)) (lam := Real.log (K' / K))
    (Lp := logs Cp g) (Lt := logs Ct g) (Ld := logs Cs g + logs Cb g)
    (Lf := logs Cr g + logs Ca g) (L3 := logs C₃ g) (Lh := logs Ch g) (Lo := logs C₂ g)
    (a := fun k m => diffusivityTerm μ k (lawBond μ k (R k) D) D m)
    (S := fun k => 4 * (modifiedDiffusivity μ σ k (R k) D - σ) -
      meanMoment k (R k) (∫ b, D b ∂μ))
    hK4 hKK hK2 hε ln ln (add_nonneg ln ln) (add_nonneg ln ln) ln ln ln
    (fun k hk hk' => (H1 g σ k A ℓ (R k) D μ Q hg1 (hr k hk hk') (h.free k hk) hμ hD).2)
    (Hp g σ K K' A ℓ R D μ Q hgp' h hμ hD)
    (fun k k' hk hkk hk2 hk' => Ht g σ k k' A ℓ _ _ D μ Q hgt' (htwo k k' hk hkk hk2 hk') hμ hD)
    (fun j hj => by
      obtain ⟨p1, p2, p3, p4, -, -⟩ := pair_mem hK4 hKK hK2 hj
      have hp := htwo _ _ p1 p2 p3 p4
      have r1 := Hs g σ _ _ A ℓ _ _ D μ Q hgs' hp hμ hD
      have r2 := Hb g σ _ _ A ℓ _ _ D μ Q hgb' hp hμ hD
      have r3 := Hr g σ _ _ A ℓ _ _ D μ Q hgr' hp hμ hD
      have r4 := Ha g σ _ _ A ℓ _ _ D μ Q hga' hp hμ hD
      have elam : Real.log (K' / j / (K / j)) = Real.log (K' / K) := by
        have : j ≠ 0 := by rcases hj with rfl | rfl | rfl <;> norm_num
        rw [div_div_div_cancel_right₀ this]
      rw [elam] at r4
      rw [abs_le] at r1 r2 r3 r4 ⊢
      constructor <;> linarith only [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2])
    (fun k hk hk' =>
      (H3 g σ k A ℓ (R k) D μ Q hg3 (hr k hk hk') (h.free k hk) hμ hD).2)
    (fun k hk hk' => Hh g σ k A ℓ (R k) D μ Q hgh' (hr k hk hk') (h.free k hk) hμ hD)
    (fun k hk hk' m => ((H2 g σ k k A ℓ (R k) (R k) D μ Q hg2
      ⟨hr k hk hk', hr k hk hk', le_rfl, by linarith, h.free k hk, h.free k hk⟩ hμ hD).2 m).1)
    T1 T2
  -- the contribution of the mean
  have hMd := abs_three_mean_le (M := fun k => meanMoment k (R k) (∫ b, D b ∂μ))
    (ε := g ^ (49 / 100 : ℝ)) (Lm := logs Cm g) hK4 hKK hK2 ln
    (fun k hk hk' => Hc k (R k) (hr k hk hk') (h.free k hk))
  exact abs_three_final _ _ _ _ (hC g hgm).2 ln hε (by linarith) hser hMd

end PlanarDrift
