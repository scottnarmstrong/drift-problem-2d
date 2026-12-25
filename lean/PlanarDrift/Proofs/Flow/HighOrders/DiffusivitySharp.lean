module

public import PlanarDrift.Statements.Flow.FourStep
public import PlanarDrift.Statements.Flow.Six
public import PlanarDrift.Proofs.Closing.Flow1

/-! `Flow.DiffusivitySharp.Stmt`, (7.22), §7.6: `|ã - σ| ≤ Λ ε`, and the
difference between `K'` and `K` is at most `Λ (ε² K⁻² + ε⁴)`.

As `Flow.Diffusivity.proof_of`, with the bound `Λ ε⁵ K ≤ Λ ε⁴` of `Flow.HighOrders.Stmt` for five
to 39 corrections; the terms with at least 40 corrections are at most `g² ≤ ε⁴`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowHigh

/-- The constant `c` of `sharp_series` absorbs the coefficients of the two estimates. -/
private theorem coeff_mul_le {c c₂ c₃ c₄ c₅ Y : ℝ}
    (hc : 200 * c₂ + 2 * c₃ + c₄ + 200 * c₅ + 1 ≤ c) (h2 : 0 ≤ c₂) (h5 : 0 ≤ c₅) (hY : 0 ≤ Y) :
    (6 * c₂ + 2 * c₃ + c₄ + 105 * c₅ + 1) * Y ≤ c * Y :=
  mul_le_mul_of_nonneg_right (by linarith only [hc, h2, h5]) hY

/-- The two series, for the parts of `4(ã - σ)` at `K` and `K'`: `a m` is the term with `m + 1`
corrections, and `M` the contribution of the mean correction. -/
theorem sharp_series {a a' : ℕ → ℝ} {c c₂ c₃ c₄ c₅ ε K K' σ x x' M M' G : ℝ}
    (hc : 200 * c₂ + 2 * c₃ + c₄ + 200 * c₅ + 1 ≤ c) (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃) (h4 : 0 ≤ c₄)
    (h5 : 0 ≤ c₅) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 ≤ K) (hKK : K ≤ K') (hK2 : K' ≤ 2 * K)
    (hεK : ε * K ≤ 1)
    (S1 : HasSum (fun m : ℕ => (1 - (K ^ 2)⁻¹) ^ (m + 1) * a (m + 1)) (4 * (x - σ) - M))
    (S1' : HasSum (fun m : ℕ => (1 - (K' ^ 2)⁻¹) ^ (m + 1) * a' (m + 1)) (4 * (x' - σ) - M'))
    (O1 : ∀ m : ℕ, m = 1 ∨ m = 2 → |a m| ≤ c₂ * ε ^ 2 ∧ |a' m - a m| ≤ c₂ * ε ^ 2 * (K ^ 2)⁻¹)
    (O2 : ∀ m : ℕ, |a m| ≤ (c₂ * ε * K) ^ (m + 1))
    (O2' : ∀ m : ℕ, |a' m| ≤ (c₂ * ε * K') ^ (m + 1))
    (H : ∀ m : ℕ, 4 ≤ m → m < 39 → |a m| ≤ c₅ * ε ^ 5 * K)
    (H' : ∀ m : ℕ, 4 ≤ m → m < 39 → |a' m| ≤ c₅ * ε ^ 5 * K')
    (F1 : |a 3| ≤ c₃ * ε ^ 4) (F1' : |a' 3| ≤ c₃ * ε ^ 4) (M1 : |M| ≤ c₄ * ε)
    (M2 : |M' - M| ≤ c₄ * ε ^ 2 * (K ^ 2)⁻¹) (T1 : c₂ * ε * K' ≤ 1 / 2)
    (T2 : 4 * (c₂ * ε * K') ^ 40 ≤ G) (hG : G ≤ ε ^ 4) :
    |x - σ| ≤ c * ε ∧ |x' - x| ≤ c * (ε ^ 2 * (K ^ 2)⁻¹ + ε ^ 4) := by
  set q := c₂ * ε * K' with hqd
  set r := c₂ * ε * K with hrd
  have hr : 0 ≤ r := by positivity
  have hq : r ≤ q := mul_le_mul_of_nonneg_left hKK (by positivity)
  have E : c₅ * ε ^ 5 * K ≤ c₅ * ε ^ 4 := by
    calc _ = c₅ * ε ^ 4 * (ε * K) := by ring
      _ ≤ c₅ * ε ^ 4 := mul_le_of_le_one_right (mul_nonneg h5 (pow_nonneg hε.le 4)) hεK
  have E' : c₅ * ε ^ 5 * K' ≤ 2 * (c₅ * ε ^ 4) := by
    have : c₅ * ε ^ 5 * K' ≤ c₅ * ε ^ 5 * (2 * K) :=
      mul_le_mul_of_nonneg_left hK2 (mul_nonneg h5 (pow_nonneg hε.le 5))
    linarith only [this, E]
  set δ := (K ^ 2)⁻¹ with hδ
  set δ' := (K' ^ 2)⁻¹ with hδ'
  have d0 : 0 ≤ δ := by positivity
  have d0' : 0 ≤ δ' := by positivity
  have d1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
  have hK0 : 0 < K := by linarith only [hK]
  have d2 : δ' ≤ δ := inv_anti₀ (pow_pos hK0 2) (pow_le_pow_left₀ hK0.le hKK 2)
  have g1 {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) (y : ℝ) : |(1 - t) ^ m * y| ≤ |y| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith only [ht1]) m)]
    exact mul_le_of_le_one_left (abs_nonneg y)
      (pow_le_one₀ (by linarith only [ht1]) (by linarith only [ht]))
  have g2 := g1 d0 d1
  have g2' := g1 d0' (d2.trans d1)
  have B1 := FlowDiff.abs_series_le S1 hr (hq.trans T1) (b₀ := c₂ * ε ^ 2) (b₂ := c₃ * ε ^ 4)
    (b₃ := c₅ * ε ^ 4) (c := 1)
    (fun m hm => (g2 _ _).trans (O1 (m + 1) (by omega)).1) ((g2 _ _).trans F1)
    (fun m hm hm' => (g2 _ _).trans ((H (m + 1) (by omega) (by omega)).trans E))
    fun m _ => by rw [one_mul]; exact (g2 _ _).trans (O2 (m + 1))
  have B2 := FlowDiff.abs_series_le (S1'.sub S1) (hr.trans hq) T1
    (b₀ := 3 * (c₂ * ε ^ 2 * δ)) (b₂ := 2 * (c₃ * ε ^ 4)) (b₃ := 3 * (c₅ * ε ^ 4)) (c := 2)
    (fun m hm => ?_) ?_ (fun m hm hm' => ?_) fun m _ => ?_
  · have T3 : 4 * r ^ 40 ≤ ε ^ 4 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hq 40) zero_le_four).trans (T2.trans hG)
    have T4 := T2.trans hG
    have h4x (y : ℝ) : |4 * y| = 4 * |y| := by rw [abs_mul, abs_of_pos four_pos]
    constructor
    · have p2 : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1 two_ne_zero
      have p4 : ε ^ 4 ≤ ε := pow_le_of_le_one hε.le hε1 four_ne_zero
      have q2 := mul_le_mul_of_nonneg_left p2 h2
      have q3 := mul_le_mul_of_nonneg_left p4 h3
      have q5 := mul_le_mul_of_nonneg_left p4 h5
      have a := abs_sub_abs_le_abs_sub (4 * (x - σ)) M
      rw [h4x] at a
      refine le_trans ?_ (coeff_mul_le (c₂ := c₂) (c₃ := c₃) (c₄ := c₄) (c₅ := c₅) hc h2 h5 hε.le)
      linarith only [a, B1, M1, T3, p4, q2, q3, q5, abs_nonneg (x - σ), mul_nonneg h2 hε.le,
        mul_nonneg h3 hε.le, mul_nonneg h5 hε.le, hε.le]
    · have hY : 0 ≤ ε ^ 2 * δ := mul_nonneg (sq_nonneg ε) d0
      have hZ : 0 ≤ ε ^ 4 := pow_nonneg hε.le 4
      have e : 4 * (x' - σ) - M' - (4 * (x - σ) - M) = 4 * (x' - x) - (M' - M) := by ring
      have a := abs_sub_abs_le_abs_sub (4 * (x' - x)) (M' - M)
      rw [h4x] at a
      rw [e, mul_assoc c₂] at B2
      rw [mul_assoc c₄] at M2
      refine le_trans ?_ (coeff_mul_le (c₂ := c₂) (c₃ := c₃) (c₄ := c₄) (c₅ := c₅) hc h2 h5
        (add_nonneg hY hZ))
      linarith only [a, B2, M2, T4, abs_nonneg (x' - x), mul_nonneg h2 hZ, mul_nonneg h3 hY,
        mul_nonneg h4 hZ, mul_nonneg h5 hY, hY]
  · -- two and three corrections
    obtain ⟨o1, o2⟩ := O1 (m + 1) (by omega)
    have e : (1 - δ') ^ (m + 1) * a' (m + 1) - (1 - δ) ^ (m + 1) * a (m + 1) =
        (1 - δ') ^ (m + 1) * (a' (m + 1) - a (m + 1)) +
          ((1 - δ') ^ (m + 1) - (1 - δ) ^ (m + 1)) * a (m + 1) := by ring
    have e2 : |(1 - δ') ^ (m + 1) - (1 - δ) ^ (m + 1)| ≤ 2 * δ := by
      have t : 1 - δ ≤ 1 - δ' := by linarith only [d2]
      rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (sub_nonneg.2 d1) t _))]
      interval_cases m
      · rw [zero_add, pow_one, pow_one]
        linarith only [d0, d0']
      · calc _ = (δ - δ') * (2 - δ - δ') := by ring
          _ ≤ δ * 2 := mul_le_mul (by linarith only [d0']) (by linarith only [d0, d0'])
            (by linarith only [d1, d2]) d0
          _ = _ := mul_comm _ _
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have e3 := (g2' (m + 1) _).trans o2
    have e4 : |((1 - δ') ^ (m + 1) - (1 - δ) ^ (m + 1)) * a (m + 1)| ≤
        2 * δ * (c₂ * ε ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul e2 o1 (abs_nonneg _) (mul_nonneg zero_le_two d0)
    linarith only [e3, e4]
  · refine (abs_sub _ _).trans ?_
    linarith only [(g2' 3 (a' 3)).trans F1', (g2 3 (a 3)).trans F1]
  · refine (abs_sub _ _).trans ?_
    have e1 := (g2' (m + 1) _).trans ((H' (m + 1) (by omega) (by omega)).trans E')
    have e2 := (g2 (m + 1) _).trans ((H (m + 1) (by omega) (by omega)).trans E)
    linarith only [e1, e2]
  · refine (abs_sub _ _).trans ?_
    have e1 := (g2' (m + 1) _).trans (O2' (m + 1))
    have e2 := (g2 (m + 1) _).trans (O2 (m + 1))
    have e3 : r ^ (m + 1 + 1) ≤ q ^ (m + 1 + 1) := pow_le_pow_left₀ hr hq _
    linarith only [e1, e2, e3]

end PlanarDrift.FlowHigh

namespace PlanarDrift

open FlowDiff FlowHigh in
theorem Flow.DiffusivitySharp.proof_of (hH : Flow.HighOrders.Stmt) :
    Flow.DiffusivitySharp.Stmt := by
  intro L
  obtain ⟨g₁, hg₁, H1⟩ := Flow.Moment.proof L
  obtain ⟨C₂, g₂, hg₂, H2⟩ := Flow.SecondOrders.proof L
  obtain ⟨C₃, g₃, hg₃, H3⟩ := Flow.FourSecond.proof L
  obtain ⟨C₄, g₄, hg₄, H4⟩ := exists_meanPart Flow.MeanSum.proof L
  obtain ⟨g₅, hg₅, H5⟩ := (mem_nhdsGT_iff_exists_Ioc_subset (a := (0 : ℝ))).1 (eventually_tail C₂)
  obtain ⟨C₆, g₆, hg₆, H6⟩ := hH L
  obtain ⟨g₇, hg₇, H7⟩ := (mem_nhdsGT_iff_exists_Ioc_subset (a := (0 : ℝ))).1
    eventually_eps_length
  obtain ⟨C, hC⟩ : LogBd fun g =>
      200 * logs C₂ g + 2 * logs C₃ g + logs C₄ g + 200 * logs C₆ g + 1 :=
    ((((LogBd.const (by norm_num)).mul (.logs C₂)).add ((LogBd.const (by norm_num)).mul
      (.logs C₃))).add (.logs C₄)).add ((LogBd.const (by norm_num)).mul (.logs C₆))
        |>.add (.const zero_le_one)
  refine ⟨C, min (min (min g₁ g₂) (min g₃ g₄)) (min g₅ (min g₆ g₇)), by
    have : (0 : ℝ) < g₅ := hg₅
    have : (0 : ℝ) < g₇ := hg₇
    positivity, fun g σ K K' A ℓ R R' D μ _ Q hg h hμ hD => ?_⟩
  simp only [le_min_iff] at hg
  obtain ⟨⟨⟨hg1, hg2⟩, hg3, hg4⟩, hg5, hg6, hg7⟩ := hg
  have hgm := h.range.g_mem
  have hℓ : 1 ≤ ℓ := by have := h.range.three_le; omega
  have hK := h.range.length_mem.1
  have hK' := h.range'.length_mem.1
  have hεK := H7 ⟨hgm.1, hg7⟩ K h.range.length_mem.2
  obtain ⟨-, S1⟩ := H1 g σ K A ℓ R D μ Q hg1 h.range h.free hμ hD
  obtain ⟨-, S1'⟩ := H1 g σ K' A ℓ R' D μ Q hg1 h.range' h.free' hμ hD
  obtain ⟨O1, O2⟩ := H2 g σ K K' A ℓ R R' D μ Q hg2 h hμ hD
  obtain ⟨-, O2'⟩ := H2 g σ K' K' A ℓ R' R' D μ Q hg2
    ⟨h.range', h.range', le_rfl, by linarith, h.free', h.free'⟩ hμ hD
  obtain ⟨-, F1⟩ := H3 g σ K A ℓ R D μ Q hg3 h.range h.free hμ hD
  obtain ⟨-, F1'⟩ := H3 g σ K' A ℓ R' D μ Q hg3 h.range' h.free' hμ hD
  obtain ⟨M1, M2⟩ := H4 g σ K K' A ℓ R R' _ hg4 h
    (Flow.MeanCorrection.proof μ Q hμ ℓ A D hℓ hD).1.2
  obtain ⟨-, T1, T2⟩ := H5 ⟨hgm.1, hg5⟩ K' (zero_le_one.trans hK') h.range'.length_mem.2
  unfold FlowDiff.meanPart at M1 M2
  have hε := eps_mem hgm
  have hG : g ^ 2 ≤ (g ^ (49 / 100 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast g 2, ← Real.rpow_natCast (g ^ (49 / 100 : ℝ)),
      ← Real.rpow_mul hgm.1.le]
    exact Real.rpow_le_rpow_of_exponent_ge hgm.1 hgm.2.le (by norm_num)
  have n (C : ℕ) : 0 ≤ logs C g := logs_nonneg hgm.1 hgm.2.le
  obtain ⟨B1, B2⟩ := sharp_series (hC g hgm).2 (n _) (n _) (n _) (n _) hε.1 hε.2 hK h.le
    h.le_two hεK S1 S1' O1 (fun m => (O2 m).1) (fun m => (O2' m).1)
    (H6 g σ K A ℓ R D μ Q hg6 h.range h.free hμ hD)
    (H6 g σ K' A ℓ R' D μ Q hg6 h.range' h.free' hμ hD) F1 F1' M1 M2 T1 T2 hG
  exact ⟨B1, B2⟩

end PlanarDrift
